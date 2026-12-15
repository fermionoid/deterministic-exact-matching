"""Exact proof checker for the two order-two count-equation counterexamples.

Only the standard library is needed. Run with assertions enabled. No LP,
matching implementation or approximate numbers are used. We enumerate all
balanced zero-, two- and four-deletion sets and all constraints, using a
joint shift / interchange symmetry only to cache the brute-force reference.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path


def verify(m,red,filename,extra):
    V=set(range(2*m))
    E=[(i,m+(i+d)%m,int(d in red)) for i in range(m) for d in (0,2,*red)]
    adj=[[] for i in V]
    for i,j,c in E:
        adj[i].append((j,c));adj[j].append((i,c))
    data={}
    D=10**33 if extra else None
    for line in Path(__file__).with_name(filename).read_text().splitlines():
        a,*z=line.split()
        if a=="scale":
            assert D is None
            D=int(z[0])
            continue
        k=tuple(map(int,a.split(','))) if a!='-' else ()
        t,x=map(int,z)
        assert x>0 and t not in data.setdefault(k,{})
        data[k][t]=x
    assert D>0

    def canon(U):
        # In a nonempty balanced set the smallest canonical left label is 0.
        if not U:return ()
        L=[u for u in U if u<m]
        R=[u-m for u in U if u>=m]
        assert len(L)==len(R)
        return min(tuple(sorted((x-i)%m for x in A)+sorted(m+(x-i)%m for x in B))
                   for A,B in [(L,R),([-v for v in R],[-u for u in L])] for i in A)

    @lru_cache(None)
    def true(k):
        # Direct recursive permanent expansion of the residual bipartite graph.
        if ()!=k:assert canon(k)==k
        U=set(k)
        L=sorted(set(range(m))-U,key=lambda u:sum(w not in U for w,c in adj[u]))
        costs={u:tuple((1<<(v-m),c) for v,c in adj[u] if v not in U) for u in L}
        @lru_cache(None)
        def go(pos,free):
            if free==0:
                assert pos==len(L)
                return {0:1}
            P=Counter()
            for b,c in costs[L[pos]]:
                if b&free:
                    for t,n in go(pos+1,free^b).items():P[t+c]+=n
            return dict(P)
        ans=go(0,sum(1<<(v-m) for v in range(m,2*m) if v not in U))
        go.cache_clear()
        return ans

    seen=set()
    @lru_cache(None)
    def entry(k):
        truth=true(k)
        A={t:x*D for t,x in truth.items()}
        active=len(k)<4 or any(u in k and v in k for u,v,c in E)
        if k in data:
            assert active
            seen.add(k)
        if extra:
            for t,x in data.get(k,{}).items():
                assert t not in truth
                A[t]=x
        elif active:A=data.get(k,{})
        if not truth:
            assert not A
            return (0,)*(m+1)
        a,b=min(truth),max(truth)
        assert A[a]==D*truth[a] and A[b]==D*truth[b]
        assert all(a<=t<=b and 0<x<=D*len(E)**(m-len(k)//2) for t,x in A.items())
        return tuple(A.get(i,0) for i in range(m+1))

    # Imbalanced deletion sets have no completion. Deleting a further
    # bipartite edge preserves the imbalance, so all their equations are 0=0.
    rows={}
    for s in (0,1,2):
        for L in combinations(range(m),s):
            for R in combinations(range(m,2*m),s):
                U=frozenset(L+R)
                rows[U]=entry(canon(U))
    assert set(data)==seen
    checked=0
    for U,P in rows.items():
        if len(U)==4:continue
        redsum=[0]*(m+1)
        for i in V-U:
            lhs=[0]*(m+1)
            for j,w in adj[i]:
                if j in U:continue
                Q=rows[U|{i,j}]
                assert not Q[-1]
                for t,q in enumerate(Q[:-1]):
                    lhs[t+w]+=q
                    if w and i<j:redsum[t+1]+=q
            assert tuple(lhs)==P,(U,i)
            checked+=m+1
        assert redsum==[i*p for i,p in enumerate(P)],U
        checked+=m+1
    true_root=true(())
    root=rows[frozenset()]
    t=m//2
    assert (true_root.get(t,0),root[t]>0)==((0,True) if extra else (7280,False))
    if extra:assert root[t]>=D
    print(filename,len(rows),'balanced sets',checked,'scalar equations',len(seen),'file orbits',
          sum(map(len,data.values())),'entries',flush=True)
    print('root',t,'true',true_root.get(t,0),'certificate',root[t],'/',D,flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError("run without -O")
    verify(16,[1,5],"hole_count_missing.txt",False)
    verify(18,[1,7],"hole_count_extra.txt",True)
