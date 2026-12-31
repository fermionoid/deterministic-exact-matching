"""Generate small unlabeled graphs from scratch. Suppress isomorphs by
enumerating orders within a degree/neighbour-degree signature, retaining
a maximal adjacency code. Check every perfect matching as target."""
from itertools import combinations, permutations, product
from collections import defaultdict,Counter
from ultra_check_12_graphs import Graph,ids,size


def canonical(n,edges):
    adj=[0]*n
    for u,v in edges:
        adj[u]|=1<<v;adj[v]|=1<<u
    deg=list(map(size,adj))
    groups=defaultdict(list)
    for i in range(n):
        groups[(deg[i],tuple(sorted(deg[j] for j in ids(adj[i]))))].append(i)
    options=[]
    for k in sorted(groups):
        part=groups[k]
        if all(((adj[u]^adj[v]) & ~((1<<u)|(1<<v)))==0
               for u,v in combinations(part,2)):
            options.append([part])
        else:options.append(list(permutations(part)))
    def code(P):
        r=0
        for i in range(1,n):
            nb=adj[P[i]]
            for j in range(i):r=2*r+((nb>>P[j])&1)
        return r
    return max(code([i for t in q for i in t]) for q in product(*options))


def classes(n,previous):
    unique={}
    for old in previous:
        for z in range(1<<(n-1)):
            edges=old+[(i,n-1) for i in ids(z)]
            key=canonical(n,edges)
            if key not in unique:unique[key]=edges
    return list(unique.values())


def components(V,adj):
    while V:
        C=x=V&-V
        while x:
            y=x&-x
            x-=y
            z=adj[y.bit_length()-1]&V&~C
            x|=z;C|=z
        yield C
        V^=C


def odd_function(g,S):
    delta=0
    for i in ids(S):delta^=g.star[i]
    a=[size(M&delta) for M in g.A]
    if max(a)>3:return None
    return sum(1<<j for j,c in enumerate(a) if c==3)


def edge_checks(g,e,stats):
    u,v=g.E[e]
    h=g.columns[e]
    adj=list(g.nbr)
    adj[u]^=1<<v;adj[v]^=1<<u
    inad=[j for j,c in enumerate(g.columns) if j!=e and not(c&~h)]
    if inad:
        assert len(inad)==1 and g.columns[inad[0]]==h
        # Independently check that deleting both leaves a connected bipartite graph.
        a,b=g.E[inad[0]];adj[a]^=1<<b;adj[b]^=1<<a
        col={0:0};Q=[0]
        while Q:
            i=Q.pop()
            for j in ids(adj[i]):
                if j not in col:
                    col[j]=1-col[i];Q.append(j)
                assert col[i]!=col[j]
        assert len(col)==g.n
        stats['unusable']+=1
        return
    nontriv=[]
    for B in range(1,g.full):
        if not 2<=size(B)<=g.n//2:continue
        A=list(components(g.full^B,adj))
        if sum(size(X)%2 for X in A)!=size(B):continue
        assert len(A)==size(B)
        assert sum(size(X)>1 for X in A)==1
        I=sum(X for X in A if size(X)==1)
        assert I&((1<<u)|(1<<v))
        assert all(not ((X>>u)&(X>>v)&1) for X in A)
        assert all(not adj[i]&B for i in ids(B))
        nontriv.append(B)
    stats['barrier' if nontriv else 'bicritical']+=1


def check(n,family):
    stats=Counter()
    for E in family:
        g=Graph(n,E)
        if not g.A:continue
        stats['hasPM']+=1
        stats['allPM']+=len(g.A)
        witness=dict(g.singleton())
        for k,p in witness.items():
            pins=g.pins(k)
            if not pins:raise AssertionError((n,E,k,p))
            stats['tau'+str(len(pins[0]))]+=1
        if not g.brick():continue
        stats['bricks']+=1
        funcs=set(g.columns)
        for S in range(1,g.full,2):
            if 1<size(S)<n-1 and size(S)%2==1:
                f=odd_function(g,S)
                assert f!=0
                if f is not None:funcs.add(f)
        for f in funcs:
            if not f:continue
            targets=f
            for t in funcs:
                if t!=f and not t&~f:targets&=~t
            if not targets:continue
            # f is support-minimal for at least one matching, independently
            # of whether that matching even admits a singleton label.
            if f not in g.columns:
                stats['proper_cut']+=1
                continue
            for e,c in enumerate(g.columns):
                if c==f:edge_checks(g,e,stats)
    print(n,len(family),dict(stats),flush=True)


if __name__=='__main__':
    previous=[[]]
    for n in range(1,9):
        previous=classes(n,previous)
        if n%2==0:check(n,previous)
