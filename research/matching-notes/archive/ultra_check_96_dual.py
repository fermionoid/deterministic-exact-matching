"""Independent two-root feasibility/pricing test for round 96, no packages.
Actual paths/minima come from exhaustive DFS, independently of dual growth.
"""
from collections import Counter
from random import Random
from fractions import Fraction as Fr
from itertools import combinations
stats=Counter()
def delta(K,e):
    u,v=e
    return (u in K) != (v in K)

def grow(m,edges):
    # Last two vertices are leaves. Nodes are top-level sets of original points.
    n=len(m)
    leaf=n-2
    y=[Fr(0)]*n
    z={}
    nodes={frozenset([v]) for v in range(n)}
    parent={frozenset([s]):None for s in (leaf,leaf+1)}
    def trace(x):
        w=[]
        while x is not None:
            w.append(x)
            x=parent[x]
        return w
    def slack(u,v):
        return (0 if u<leaf and u^1==v else m[u]+m[v])-y[u]-y[v]-sum(
            w for K,w in z.items() if delta(K,(u,v)))
    for step in range(6*n):
        city={v:k for k in nodes for v in k}
        rate={a:0 if a not in parent else (1 if len(trace(a))%2 else -1) for a in nodes}
        assert sum(rate.values())==2
        assert all(len(a)==1 or rate[a]==1 for a in nodes)
        event=None
        for u,v in edges:
            ab=city[u],city[v]
            s=slack(u,v)
            assert s>=0
            if u<leaf and u^1==v:assert s==0
            a,b=ab
            if a==b:continue
            r=rate[a]+rate[b]
            if r<=0:continue
            if rate[a]==0:a,b=b,a
            if event is None or s/r<event[0]:
                event=(s/r,a,b)
        assert event
        time,a,b=event
        stats["updates"]+=1
        if not time:stats["zero"]+=1
        for k in nodes:
            if len(k)==1:
                y[next(iter(k))]+=time*rate[k]
            else:z[k]+=time
        if b not in parent:
            u=next(iter(b))
            mat=city[u^1]
            assert len(b)==len(mat)==1 and mat not in parent
            parent[b]=a
            parent[mat]=b
            continue
        A,B=trace(a),trace(b)
        if A[-1]!=B[-1]:
            return y,{k:w for k,w in z.items() if w},sum(y)+sum(z.values())
        p=next(k for k in A if k in B)
        blossom=set(A[:A.index(p)]+B[:B.index(p)]+[p])
        K=frozenset().union(*blossom)
        assert len(blossom)>=3 and len(blossom)%2 and len(K)%2
        assert sum(1 for u in K if u<leaf and u^1 not in K)==1
        stats["shrink"]+=1
        if any(len(k)>1 for k in blossom):stats["nested"]+=1
        nodes-=blossom
        nodes.add(K)
        z[K]=Fr(0)
        prev=parent[p]
        parent={x:(K if v in blossom else v) for x,v in parent.items() if x not in blossom}
        parent[K]=prev
    raise AssertionError("no augmentation")

def run(n,rng):
    s=2*n
    t=s+1
    E={(i,i+1) for i in range(s-1)}
    E|={(u,v) for u,v in combinations(range(s),2) if rng.random()<.19}
    # Additional edges are non-matching. No parallel edges in this test.
    m=[a for _ in range(n) for a in [rng.randrange(0,7)]*2]+[0,0]
    E=sorted(E|{(0,s),(s-1,t)})
    rng.shuffle(E)
    y,z,d=grow(m,E)
    adj=[[] for _ in range(s)]
    for u,v in E:
        if v<s and u^1!=v:
            adj[u].append(v);adj[v].append(u)
        cost=0 if u^1==v else m[u]+m[v]
        bound=y[u]+y[v]+sum(w for K,w in z.items() if delta(K,(u,v)))
        assert bound<=cost
        if u^1==v:assert bound==0
    for u in range(t+1):
        assert abs(y[u])+sum(w for K,w in z.items() if u in K)<=d/2
    for K in z:
        assert not {s,t}&K and len(K)%2
        assert all(not K&H or K<=H or H<=K for H in z)
        assert sum(1 for u in K if u^1 not in K)==1
    if z:stats["positive blossom examples"]+=1
    if any(K<H for K in z for H in z):stats["positive nested examples"]+=1
    def walk(row):
        yield tuple(row)
        for v in adj[row[-1]]:
            if v not in row:
                yield from walk(row+[v,v^1])
    P=list(walk([0,1]))
    w=lambda J:sum(m[u] for u in J)
    assert min(w(J) for J in P if J[-1]==s-1)==d
    lam=[m[u]-y[u] for u in range(t+1)]
    def counts(J,K):
        edges=list(zip(J,J[1:]))
        return (sum(delta(K,e) for e in edges[::2]),sum(delta(K,e) for e in edges[1::2]))
    for J in P:
        if J[-1]!=s-1 or w(J)!=d:continue
        stats["minimum paths"]+=1
        full=(s,)+J+(t,)
        for K in z:
            assert sum(delta(K,e) for e in zip(full,full[1:])) in (0,2)
            extra=sum(delta(K,(u,u+1)) for u in range(0,s,2) if u not in J)
            assert extra+sum(delta(K,e) for e in zip(full[::2],full[1::2]))==1
            if extra:stats["untouched"]+=1
        for i in range(0,len(J),2):
            for k in range(i+2,len(J)+1,2):
                W=J[i:k]
                total=w(W)
                for K,price in z.items():
                    f,g=counts(W,K)
                    assert f<=1 and g<=1
                    extra=sum(x in K for x in (W[0],W[-1]))
                    h=sum(x in K and (x^1) in K for x in (W[0],W[-1]))
                    assert f-g>=extra-2*h
                    total+=(f-g)*price
                assert total==lam[W[0]]+lam[W[-1]]
                stats["intervals"]+=1
    D=sum(m)
    for v in range(s):
        for J in walk([v,v^1]):
            if J[-1]<v:continue
            rhs=lam[v]+lam[J[-1]]
            loss=0
            for K,price in z.items():
                f,g=counts(J,K)
                inside=v in K or J[-1] in K
                rhs+=price*(g-f)
                if not inside:assert g>=f
                if not any(x in K and (x^1) in K for x in J[::2]):continue
                if not inside and f==g==1:
                    stats["normal"]+=1
                    continue
                if not inside:
                    assert g-f>=2
                    stats["exception outside"]+=1
                else:stats["exception endpoint"]+=1
                loss+=price
            assert rhs<=w(J)
            assert 2*loss<=D+4*d
            stats["saturated paths"]+=1
    stats["instances"]+=1
if __name__=="__main__":
    rng=Random(96002)
    for i in range(600):
        run(2+i%6,rng)
    print(stats)

