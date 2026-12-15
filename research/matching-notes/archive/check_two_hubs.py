"""Verify the two-universal-vertex reduction from two-color matchings."""
from itertools import product,combinations
from random import Random
from collections import Counter
from paired_minors_search import Case


def reduce(n,E):
    T=list(range(n))
    def root(x):
        while T[x]!=x:x=T[x]
        return x
    by_color=set()
    for u,v,c in E:
        T[root(u)]=root(v)
        by_color.add((min(u,v),max(u,v),c))
    for j in range(1,n):
        if root(j)!=root(0):
            by_color.add((0,j,0))
            T[root(j)]=root(0)
    H=[]
    a=n
    for u,v,c in sorted(by_color):
        if c:
            H.extend([(u,a,1),(a,a+1,0),(a+1,v,1)])
            a+=2
        else:H.append((u,v,0))
    for v in range(a):
        H.extend([(a,v,int(v>=n)),(a+1,v,int(v<n))])
    H.append((a,a+1,0))
    return a+2,H


def check(n,E):
    G=Case(n,E)
    W=set(w for w,M in G.pm)
    G.rec.cache_clear()
    if not W:return Counter()
    m,A=reduce(n,E)
    assert len({frozenset((u,v)) for u,v,c in A})==len(A)
    J=Case(m,A)
    full=J.full
    Z={w for w,M in J.pm}
    assert {w//2 for w in Z if w%2==0}==W
    assert all(w in Z for w in range(min(Z),max(Z)+1) if w%2)
    assert all((w%2==0)==bool(M>>(len(A)-1)) for w,M in J.pm)
    for i,j in combinations(range(m),2):
        assert J.rec(full^(1<<i)^(1<<j))
    J.rec.cache_clear()
    return Counter(cases=1,perfect=len(J.pm),even=len(W),gaps=max(Z)-min(Z)+1-len(Z))


if __name__=="__main__":
    total=Counter()
    U=list(combinations(range(4),2))
    for a in product(range(3),repeat=len(U)):
        E=[(u,v,s-1) for (u,v),s in zip(U,a) if s]
        total+=check(4,E)
    print(total,flush=True)
    rng=Random(486)
    for n in (2,4,6,8):
        for i in range(40):
            E=[(v,v+1,rng.randrange(2)) for v in range(0,n,2)]
            E.extend((v,u,rng.randrange(2)) for u,v in combinations(range(n),2) if rng.random()<.16)
            total+=check(n,E)
        print(n,total,flush=True)
