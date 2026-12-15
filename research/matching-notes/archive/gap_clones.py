"""Check native/cloned chord construction on small even cycles, no pruning.
Uses direct tests on physical positions. The exponential lower bound uses
the counting argument in gap_clones.md, not these finite tests.
"""
from itertools import combinations,product
from random import Random
from cyclic_gaps import gaps

def build(p):
    m=len(p)
    q=2*m
    assert sorted(p)==list(range(1,m+1))
    A,B=[],[]
    for i in range(1,q+1):
        A.append((i,i%2))
        if i>1:A.append((-i+1,(i-1)%2))
    for j,odd in enumerate(p,1):
        for i in 2*j,2*odd-1:
            B.append((i,1-i%2))
            if i<q:B.append((-i,1-i%2))
    C={}
    t=1
    for block in A,B:
        for i,sign in block:
            t+=(t-sign)%2
            C.setdefault(i,[]).append(t)
            t+=1
        t+=2
    L=t+t%2
    assert L%2==0 and all((y-x)%2 and 1<y-x<L-1 for x,y in C.values())
    return C,L

def test(p,all_choices=False):
    m=len(p)
    q=m*2
    C,N=build(p)
    S=tuple(range(1,q+1))
    assert not gaps(C,S)
    if all_choices:
        totals=[T for T in combinations(C,q) if not gaps(C,T)]
    else:
        totals=[T for T in product(*([(i,-i) for i in S[:-1]]+[(q,)])) if not gaps(C,T)]
    assert len(totals)==1 and set(totals[0])==set(S)
    prefixes=0
    tested=0
    d=m
    h=m
    for R in combinations(S,m):
        g=gaps(C,R)
        if len(g)>2:continue
        prefixes+=1
        I={i for i in R if i<q and i+1 not in R}
        d=min(d,len(I))
        boundary=set(x for pair in g for x in pair)
        J=[i for i in I if boundary.isdisjoint(C[i])]
        h=min(h,len(J))
        for l in range(len(J)+1):
            for U in combinations(J,l):
                T=tuple(-i if i in U else i for i in R)
                assert gaps(C,T)==g
                tested+=1
    return m,N,prefixes,tested,d,h

if __name__=='__main__':
    rng=Random(12744)
    for m in range(2,10):
        p=list(range(1,m+1))
        rng.shuffle(p)
        print(p,test(p,m<=4),flush=True)
