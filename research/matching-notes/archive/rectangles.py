"""Tests of reassigning both terminals of repeated exterior pairs."""
from check_switch import *
from signed_partition import alt
from cycle_span import bits,pc
from itertools import product
from functools import lru_cache
from collections import Counter

def colorings(N):
    if not N:yield ();return
    a=N[0];R=N[1:]
    for B in colorings(R):
        yield ((a,),)+B
        for j,b in enumerate(B):
            yield B[:j]+((a,)+b,)+B[j+1:]

def orientations(M,C):
    def choices(B):
        for H in range(1<<(len(B)-1)):
            yield tuple(M[i][::-1] if j and H>>(j-1)&1 else M[i] for j,i in enumerate(B))
    return product(*(choices(B) for B in C))

def reassign(L,ret=False):
    N=sum(map(len,L))
    F=(1<<(2*N))-1
    P=F//3
    options=[[(1<<a)|(1<<b) for a,_ in B for _,b in B]+[0] for B in L]
    good=[[] for _ in range(2*N)]
    for order in product(*options):
        s=sum(order)
        if not s or not alt(s,P):continue
        for i in bits(s):good[i].append(s)
    @lru_cache(None)
    def visit(S):
        if not S:return ()
        v=(S&-S).bit_length()-1
        for mask in good[v]:
            if S&mask!=mask:continue
            T=visit(S^mask)
            if T is not None:return (mask,)+T
    if ret:return visit(F),good
    return visit(F)!=None

def test(n,limit=2):
    C=Counter()
    cols=sorted([col for col in colorings(list(range(n))) if max(map(len,col))<=limit],key=len,reverse=True)
    for M in pairing(list(range(2*n))):
        if not tree(M):continue
        R=exceptions(M,adjacent(M))
        for col in cols:
            if len(col)>n-2:continue
            if any((i,j) in R for B in col for i,j in combinations(B,2)):continue
            for L in orientations(M,col):
                C[tuple(sorted(map(len,col)))]+=1
                if not reassign(L):
                    print('failure',n,limit,M,adjacent(M),R,L,flush=True)
                    return False
    print('ok',n,limit,C,flush=True)
    return True
if __name__=='__main__':
    for k in [2,9]:
        for n in range(3,8):
            if not test(n,k):break
