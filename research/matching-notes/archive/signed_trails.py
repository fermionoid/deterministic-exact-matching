"""Low-degree queries on even sets for signed conservative weights.

See signed_trails.md. Vertex labels 0..n-1, ordered edge list (u,v,w).
All values, including powers used to break ties, are integers.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations,product
from math import comb
from trail_degree import bits,boundary,cost,metric

def positive_paths(n,E):
    positive=[e for e,(i,j,c) in enumerate(E) if c>=0]
    small=metric(n,[E[e] for e in positive])
    return [[None if f is None else sum(1<<positive[e] for e in bits(f))
             for f in row] for row in small]

def negative_paths(n,E):
    """List all undirected nonempty tree paths for each negative component."""
    adj=[[] for _ in range(n)]
    for e,(u,v,w) in enumerate(E):
        if w<0:
            adj[u].append((v,e))
            adj[v].append((u,e))
    seen=set()
    out=[]
    for root in range(n):
        if not adj[root] or root in seen:continue
        group=[root]
        seen.add(root)
        deg=0
        for u in group:
            deg+=len(adj[u])
            for v,e in adj[u]:
                if v not in seen:
                    group.append(v)
                    seen.add(v)
        if deg!=2*(len(group)-1):
            raise ValueError("negative edges contain a cycle")
        paths=[]
        for s in group:
            work=[(s,0)]
            for u,x in work:
                if s<u:paths.append((s,u,x))
                for v,e in adj[u]:
                    if not x>>e&1: work.append((v,x|(1<<e)))
        out.append(paths)
    return out

def regimens(trees,d):
    """Each entry of a regimen is a list of choices sharing one use bit."""
    # If at least one tree is visited, a in (1) is at least 1.
    max_extra=max(0,d-1)
    yield trees
    for r in range(1,min(len(trees),max_extra)+1):
        for J in combinations(range(len(trees)),r):
            rest=[tree for j,tree in enumerate(trees) if j not in J]
            for widths in product(range(1,max_extra+1),repeat=r):
                if sum(widths)>max_extra:continue
                choices=[]
                for j,h in zip(J,widths):
                    valid=[]
                    for sub in combinations(trees[j],h+1):
                        if all(not (a[2]&b[2]) for a,b in combinations(sub,2)):
                            valid.append(sub)
                    choices.append(valid)
                for sub in product(*choices):
                    yield rest+[[path] for paths in sub for path in paths]

def packed_row(s,m,d):
    """Truth values of square-free monomials through degree d, colex order."""
    mask=1
    offset=1
    edges=list(bits(s))
    for j in range(1,min(len(edges),d)+1):
        for subset in combinations(edges,j):
            rank=sum(comb(e,i+1) for i,e in enumerate(subset))
            mask|=1<<(offset+rank)
        offset+=comb(m,j)
    return mask

def candidates(n,E,d,check=True):
    """Yield actual supports (some may occur multiple times).

    The theorem assumes conservativity. check=True verifies it first with
    ordinary matching, except when all lengths are nonnegative.
    """
    if d<0 or n<0 or any(u<0 or u>=n or v<0 or v>=n for u,v,w in E):
        raise ValueError("bad degree or graph")
    if check and any(w<0 for u,v,w in E):
        feasible=unrestricted(n,E,0)
        if feasible is None or feasible[0]<0:
            raise ValueError("negative cycle")
    m=len(E)
    d=min(d,m)
    P=positive_paths(n,E)
    trees=negative_paths(n,E)
    marks=[(u,v,1<<i) for i,(u,v,w) in enumerate(E) if w>=0]

    @lru_cache(None)
    def fine(x):
        return (cost(E,x)<<m)+x
    @lru_cache(10000)
    def row(x):
        return packed_row(x,m,d)

    def compress(pool):
        basis={}
        kept=[]
        for x,c in sorted(pool.items(),key=lambda t:(t[1],t[0])):
            r=row(x)
            while r:
                j=r.bit_length()
                if j not in basis:
                    basis[j]=r
                    kept.append((x,c))
                    break
                r^=basis[j]
        return kept

    def put(dest,key,src,flip,extra):
        pool=dest[key]
        for x,c in src:
            y=x^flip
            if y not in pool or pool[y]>c+extra:
                pool[y]=c+extra
    # Every layer after the first contains only open states on arrival.
    # Hence it is safe to compress closed states once, after all closures.
    for options in regimens(trees,d):
        closed=defaultdict(dict,{(0,0):{0:0}})
        opened=defaultdict(dict)
        while closed or opened:
            starts={}
            for key,pool in opened.items():
                U,i,s,v=key
                rows=compress(pool)
                starts[key]=rows
                t=P[v][s]
                if t is not None:put(closed,(U,i),rows,t,fine(t))
            for key,pool in closed.items():
                U,i=key
                rows=compress(pool)
                for x,c in rows:
                    yield x
                starts[U,i,None,None]=rows
            new=defaultdict(dict)
            for (U,i,s,v),rows in starts.items():
                def choices():
                    if i<d:yield U,i+1,marks
                    for j,paths in enumerate(options):
                        if not U>>j&1:yield U|(1<<j),i,paths
                for U1,i1,ways in choices():
                    for a,b,f in ways:
                        for u,w in ([(a,b)] if a==b else [(a,b),(b,a)]):
                            for src in (range(n) if s is None else [v]):
                                p=P[src][u]
                                if p is None:continue
                                put(new,(U1,i1,src if s is None else s,w),rows,
                                    p^f,fine(p)+fine(f))
            opened=new
            closed=defaultdict(dict)
        fine.cache_clear()

def solve(n,E,d,q,check=True):
    return min(((cost(E,x),x) for x in candidates(n,E,d,check) if q(x)),default=None)

def unrestricted(n,E,T):
    """Minimum cost T-join. T is a vertex bitset. NetworkX 3.2+ when needed."""
    if T<0 or T>>n:raise ValueError("invalid boundary")
    base=sum(1<<e for e,(u,v,w) in enumerate(E) if w<0)
    R=list(bits(T^boundary(E,base)))
    if len(R)%2:return None
    if not R:return cost(E,base),base
    import networkx as nx
    absE=[(u,v,abs(w)) for u,v,w in E]
    P=metric(n,absE)
    g=nx.Graph()
    g.add_nodes_from(R)
    for u,v in combinations(R,2):
        if P[u][v] is not None:
            g.add_edge(u,v,weight=-cost(absE,P[u][v]))
    pm=nx.max_weight_matching(g,maxcardinality=True)
    if len(pm)*2!=len(R):return None
    y=base
    for u,v in pm:y^=P[u][v]
    assert boundary(E,y)==T
    return cost(E,y),y

def solve_join(n,E,T,d,q):
    ref=unrestricted(n,E,T)
    if ref is None:return None
    opt,x=ref
    signed=[(u,v,(-1 if x>>e&1 else 1)*w) for e,(u,v,w) in enumerate(E)]
    out=solve(n,signed,d,lambda y:q(y^x),check=False)
    if out is None:return None
    val,y=out
    z=x^y
    assert boundary(E,z)==T and cost(E,z)==opt+val and q(z)
    return opt+val,z
