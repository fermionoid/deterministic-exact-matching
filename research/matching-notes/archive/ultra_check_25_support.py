"""Exhaust the support claim for all binary simple graphs on six vertices,
and all nonzero/zero F3 edge assignments of a four-vertex doubled 4-cycle.
Only nonvacuous degrees d < s are necessary, and these are at most 1
unless there are no effective perfect matchings.
"""
from itertools import combinations, product
from collections import Counter
from ultra_check_25_examples import matchings


def rank(n,edges,coeff,p):
    A=[[0]*n for _ in range(n)]
    for (i,j),c in zip(edges,coeff):
        A[i][j]=(A[i][j]+c)%p
        A[j][i]=(-A[i][j])%p
    k=0
    for j in range(n):
        piv=next((i for i in range(k,n) if A[i][j]),None)
        if piv is None:continue
        A[k],A[piv]=A[piv],A[k]
        inv=pow(A[k][j],-1,p)
        for i in range(k+1,n):
            if A[i][j]:
                t=inv*A[i][j]
                A[i]=[(u-t*v)%p for u,v in zip(A[i],A[k])]
        k+=1
    return k


def check(n,edges,p):
    pm=matchings(n,edges)
    sign={}
    for m in pm:
        a=[x for e in m for x in edges[e]]
        sign[m]=(-1)**sum(x>y for x,y in combinations(a,2))
    hist=Counter()
    for c in product(range(p),repeat=len(edges)):
        M=[m for m in pm if all(c[e] for e in m)]
        if not M:
            hist[None]+=1
            continue
        r=rank(n,edges,c,p)
        assert r%2==0
        s=(n-r)//2
        hist[s]+=1
        assert s<=2 and len(M)>=2**s
        if not s:continue
        weights=[]
        for m in M:
            w=sign[m]
            for e in m:w*=c[e]
            weights.append(w%p)
        assert sum(weights)%p==0
        if s==1:continue
        # Enumerate the image of the degree-one evaluation matrix.
        ones=(1,)*len(M)
        span={(0,)*len(M)}
        for col in [ones]+[tuple(int(e in m) for m in M) for e in range(len(c))]:
            assert sum(u*v for u,v in zip(col,weights))%p==0
            span={tuple((u+t*v)%p for u,v in zip(y,col)) for t in range(p) for y in span}
        assert min(sum(x!=0 for x in y) for y in span if any(y))>=2
    assert sum(hist.values())==p**len(edges)
    print('n, p, assignments, by s (None means no effective PM)',n,p,sum(hist.values()),dict(hist))


if __name__=='__main__':
    check(6,list(combinations(range(6),2)),2)
    check(4,[(0,1),(1,2),(2,3),(0,3)]*2,3)
