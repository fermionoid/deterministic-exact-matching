"""One contraction per round, minimum parity change with uniform hole minima.

The graph is odd. Edges (u,v,c,p) can have signed integer costs and binary
labels. No loops. least_change normalizes each possible hole separately.
Output edge indices retain their original numbers.
"""
from itertools import permutations
import networkx as nx

def minimum(V,I,E):
    g=nx.Graph()
    g.add_nodes_from(sorted(V))
    for e in sorted(I):
        u,v,w,p=E[e]
        if u not in V or v not in V:continue
        if not g.has_edge(u,v) or g[u][v]["weight"] < -w:
            g.add_edge(u,v,weight=-w,edge=e)
    matching=nx.max_weight_matching(g,maxcardinality=True)
    if len(matching)*2!=len(V):return None
    return frozenset(g[u][v]["edge"] for u,v in matching)

def cost(M,E):
    return sum(E[e][2] for e in M)

def parity(M,E):
    return sum(E[e][3] for e in M)%2

def pairs(M,E):
    return {a:(b,e) for e in M for a,b in [E[e][:2],E[e][1::-1]]}

def check(V,M,E):
    mate=pairs(M,E)
    assert len(mate)==len(M)*2==len(V)-1 and set(mate)<=V
    return next(iter(V-set(mate)))

def input_graph(n,edges):
    edges=tuple(edges)
    if not n%2 or n<1:raise ValueError("expected positive odd order")
    if any(not 0<=u<n or not 0<=v<n or u==v or p not in (0,1)
           for u,v,w,p in edges):raise ValueError("invalid edge")
    return set(range(n)),dict(enumerate(edges))

def holes(V,E):
    M={t:minimum(V-{t},E,E) for t in V}
    if any(s is None for s in M.values()):raise ValueError("some hole impossible")
    return M

def core(V,E,target):
    """Precondition: all hole minima coincide. Return matching or None."""
    if target not in (0,1):raise ValueError("binary label expected")
    best=None
    lower=None
    for M in _candidates(V,E):
        # The first row always has the common minimum.
        if lower is None:lower=cost(M,E)
        if parity(M,E)==target:
            w=cost(M,E)
            if w==lower:return M
            if best is None or w<best[0]:best=w,M
    return best and best[1]

def solve(n,edges,target):
    V,E=input_graph(n,edges)
    if target not in (0,1):raise ValueError("binary label expected")
    A=holes(V,E)
    if len({cost(M,E) for M in A.values()})!=1:raise ValueError("hole minima differ")
    M=core(V,E,target)
    if M is None:return None
    assert parity(M,E)==target
    return cost(M,E),check(V,M,E),sorted(M)

def least_change(n,edges):
    """Minimum cost increase, relative to the optimum with the *same* hole."""
    V,E=input_graph(n,edges)
    A=holes(V,E)
    h={v:cost(M,E) for v,M in A.items()}
    l={v:parity(M,E) for v,M in A.items()}
    B={i:(u,v,w+h[u]+h[v],p^l[u]^l[v]) for i,(u,v,w,p) in E.items()}
    M=core(V,B,1^(sum(l.values())%2))
    if M is None:return None
    x=check(V,M,E)
    assert parity(M,E)!=l[x]
    return cost(M,E)-h[x],x,sorted(M),sorted(A[x])

def catalog(n,edges):
    """Return a universal list of true near matchings for all cost prefixes.
    Requires common minimum across holes. No label tests in construction.
    """
    V,E=input_graph(n,edges)
    A=holes(V,E)
    if len({cost(M,E) for M in A.values()})!=1:raise ValueError("hole minima differ")
    return sorted({tuple(sorted(M)) for M in _candidates(V,E)},
                  key=lambda M:(cost(M,E),M))

def _candidates(V,E):
    """Stream the full list, lifting edge IDs through the contraction stack."""
    orig=E
    initial=V
    stack=[]
    def lift(M):
        for parent,group,root,join in reversed(stack):
            port=next((v for f in M for v in parent[f][:2] if v in group),root)
            M=M|join[port]
        check(initial,M,orig)
        return M
    while len(V)>1:
        f=min(E,key=lambda e:(E[e][2],e))
        u,v,beta,_=E[f]
        Pu=minimum(V-{u},E,E)
        Pv=minimum(V-{v},E,E)
        maps=[pairs(Pv,E),pairs(Pu,E)]
        x=u
        path=[]
        vertices=[x]
        while x!=v:
            x,e=maps[len(path)%2][x]
            assert E[e][2]==beta and x not in vertices
            vertices.append(x)
            path.append(e)
        path.append(f)
        S=set(vertices)
        D=V-S
        P=frozenset(e for e in Pu if E[e][0] in D)
        m=len(S)
        mu={t:frozenset(path[(i+j)%m] for j in range(1,m,2))
            for i,t in enumerate(vertices)}
        def exposed(a,b):
            return frozenset(e for e in mu[a] if b not in E[e][:2])
        for h in vertices:yield lift(P|mu[h])
        outside={}
        cuts=[]
        for e,(a,b,w,p) in E.items():
            if a in S and b in S:
                yield lift(P|exposed(a,b)|{e})
                continue
            if a in S or b in S:
                if b in S:a,b=b,a
                cuts.append((e,a,b))
                outside[e]=(u,b,w,p)
            else:
                outside[e]=E[e]
        cache={}
        for (e,a,x),(g,b,y) in permutations(cuts,2):
            if a==b or x==y:continue
            key=frozenset((x,y))
            if key not in cache:cache[key]=minimum(D-key,E,E)
            L=cache[key]
            if L is None:continue
            yield lift(L|{e,g}|exposed(a,b))
            yield lift(L|{e}|mu[a])
        stack.append((E,S,u,mu))
        E=outside
        V=D|{u}
    yield lift(frozenset())

def apex_catalog(n,edges,o):
    """Even-order graph, every possible partner of o appears in an optimum."""
    edges=tuple(edges)
    if n<2 or n%2 or o not in range(n):
        raise ValueError("bad order, apex or label")
    rest=sorted(set(range(n))-{o})
    idx={v:i for i,v in enumerate(rest)}
    spokes={v:[] for v in rest}
    inside=[]
    for e,(u,v,c,p) in enumerate(edges):
        if u not in range(n) or v not in range(n) or u==v or p not in (0,1):
            raise ValueError("invalid edge")
        if o in (u,v):spokes[u^v^o].append(e)
        else:inside.append(e)
    if not all(spokes.values()):raise ValueError("not universal")
    use={v:min(F,key=lambda i:(edges[i][2],i)) for v,F in spokes.items()}
    weights={v:edges[e][2] for v,e in use.items()}
    labels={v:edges[e][3] for v,e in use.items()}
    F=[(idx[i],idx[j],w-weights[i]-weights[j],p^labels[i]^labels[j])
       for e in inside for i,j,w,p in [edges[e]]]
    A=holes(set(range(n-1)),dict(enumerate(F)))
    if len({cost(M,F) for M in A.values()})!=1:raise ValueError("unequal minima")
    result=set()
    def save(M):
        assert sorted(v for e in M for v in edges[e][:2])==list(range(n))
        result.add(tuple(sorted(M)))
    for h,M in A.items():
        for e in spokes[rest[h]]:
            save([e]+[inside[j] for j in M])
    V=set(range(n-1))
    for M in _candidates(V,dict(enumerate(F))):
        h=check(V,M,F)
        save([use[rest[h]]]+[inside[e] for e in M])
    return sorted(result,key=lambda M:(cost(M,edges),M))

def apex(n,edges,o,target):
    """Cheapest matching of prescribed parity via the universal apex list."""
    edges=tuple(edges)
    if target not in (0,1):raise ValueError("binary label expected")
    for M in apex_catalog(n,edges,o):
        if parity(M,edges)==target:return cost(M,edges),list(M)
    return None
