"""Build a physical bipartite edge list; check all optimum counts by row DP, not by classifying cycles."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction

def graph(h):
    assert h>=2
    n=2*h
    E=[]
    for i in range(n):
        E.append((i,i,int(i%2==0),h-1))
    for i in range(n):
        j=(i+1)%n
        for a,b in ((i,j),(j,i)):
            red=1 if i==0 else 0 if i==1 else int(a%2==0)
            E.append((a,b,red,0 if i<2 else h))
    assert len(E)==len(set((i,j) for i,j,w,c in E))==3*n
    return E

def best(h):
    n=2*h; E=graph(h)
    rows=[[]for _ in range(n)]
    for u,v,a,c in E:rows[u].append((v,a,c))
    @lru_cache(None)
    def opt(i,mask,r):
        if r<0 or r>n-i:return None
        if i==n:return 0,Counter({0:1})
        val=None;counts=Counter()
        for v,w,c in rows[i]:
            if mask>>v&1:continue
            m=mask|(1<<v)
            # Any untaken column other than 0 that no future row can use.
            if i>=2 and not (m>>(i-1)&1):continue
            b=opt(i+1,m,r-w)
            if not b:continue
            p=b[0]+c
            if val is None or p<val:counts.clear();val=p
            if val==p:
                for t,k in b[1].items():counts[t+2*(i!=v)]+=k
        return None if val is None else (val,counts)
    value,counts=opt(0,0,h)
    assert value==n*(h-1) and counts=={0:1,2*n:2}
    for d in (0,1,-1):
        M=[e for e in E if (e[1]-e[0]-d)%n==0]
        assert len(M)==len(set(v for u,v,w,c in M))==n
        assert sum(e[2] for e in M)==h and sum(e[3]for e in M)==value
    mass=Counter()
    for i in range(n):
        for e in ((i,(i+1)%n),((i+1)%n,i)):mass[e]+=Fraction(1,3)
    assert all(mass[(i,j)]==Fraction(1,3) for i,j,w,c in E if i!=j)
    W=sum(mass.values())
    if h>=97:assert W>8*2**4
    print('n,r,c,d-hist,W',n,h,value,dict(counts),W)
for h in (2,3,4,9,49,96,97,100,151):best(h)

