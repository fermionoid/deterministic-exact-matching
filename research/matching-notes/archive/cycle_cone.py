"""Integer decomposition of a chord multiset into alternating groups.
An even cycle has vertices 0..n-1. Non-cycle edges are specified by endpoint pairs.
Return (multiplicity, chord-ID set) records, or None on obstruction.
"""
from math import gcd
from partition_chords import partition_chords

def interval_rows(n,E):
    m=len(E)
    for a in range(n):
        for d in range(1,n+1):
            for s in [0,1]:
                r=[]
                for u,v in E:
                    p=(u-a)%n<d
                    q=(v-a)%n<d
                    r.append(int(p and u%2==s)+int(q and v%2==s)-int(p and q))
                yield r
    for j in range(m):
        yield [int(i==j) for i in range(m)]

def dot(a,b):return sum(x*y for x,y in zip(a,b))

def min_tight(n,E,g):
    # Mandatory chord: remove its endpoints and match all remaining vertices.
    import networkx as nx
    for j,(a,b) in enumerate(E):
        G=nx.Graph()
        G.add_nodes_from(i for i in range(n) if i!=a and i!=b)
        for i,(u,v) in enumerate(E+[(i,(i+1)%n) for i in range(n)]):
            if u in (a,b) or v in (a,b):continue
            w=g[i] if i<len(E) else 0
            if not G.has_edge(u,v) or -w>G[u][v]['weight']:
                G.add_edge(u,v,weight=-w,idx=i)
        P=nx.algorithms.matching.max_weight_matching(G,maxcardinality=True)
        if len(P)*2+2!=n:continue
        ids={j}|{G[u][v]['idx'] for u,v in P}
        x=[int(i in ids) for i in range(len(E))]
        k=dot(x,g)
        assert k>=0
        if not k:return x
    raise AssertionError("nonzero face contains no generator")

def decompose(n,E,x):
    E=list(E);X=list(x)
    if n<2 or n%2 or len(E)!=len(X) or any(not(0<=a<n and 0<=b<n and a!=b) for a,b in E):
        raise ValueError("even cycle, one count per non-loop chord")
    if any(not isinstance(v,int) or v<0 for v in X):
        raise ValueError("nonnegative integer input")
    m=len(E);rows=list(interval_rows(n,E))
    slack=[dot(r,X) for r in rows]
    if min(slack,default=0)<0:return None
    remainder=X[:];w=X[:];den=1;out=[]
    while any(w):
        g=[sum(r[i] for r,s in zip(rows,slack) if not s) for i in range(m)]
        u=min_tight(n,E,g)
        ratio=None
        for r,s in zip(rows,slack):
            a=dot(r,u)
            assert a>=0
            if a>0 and (ratio is None or s*ratio[1]<a*ratio[0]):
                ratio=s,a
        num,mul=ratio
        assert num>0
        # Step num/(mul*den). Keep all coordinates with a common denominator.
        k=num//(mul*den)
        if k:
            out.append((k,{i for i,z in enumerate(u) if z}))
            remainder=[x-k*y for x,y in zip(remainder,u)]
        den*=mul
        w=[mul*x-num*y for x,y in zip(w,u)]
        d=den
        for z in w:d=gcd(d,z)
        den//=d;w=[z//d for z in w]
        prev=slack
        slack=[dot(r,w) for r in rows]
        assert min(slack)>=0 and slack.count(0)>prev.count(0)
    assert max(remainder,default=0)<=m
    ids=[]
    V=[[] for i in range(n)]
    for i,(a,b) in enumerate(E):
        for _ in range(remainder[i]):
            V[a].append((len(ids),1-a%2*2));V[b].append((len(ids),1-b%2*2))
            ids.append(i)
    small=partition_chords([v for L in V for v in L])
    assert small is not None
    for H in small:
        F={ids[j] for j in H}
        assert len(F)==len(H)
        out.append((1,F))
    return out
