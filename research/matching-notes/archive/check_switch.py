"""Compare all 2-switches on interlacement trees with the ordinal test."""
from check_partition import pairing,tree
from itertools import combinations

def adjacent(M):
    return [{j for j,(x,y) in enumerate(M) if (u<x<v)^(u<y<v)}
            for u,v in M]

def exceptions(M,N):
    pairs=set()
    for h,A in enumerate(N):
        a,b=M[h]
        L=sorted(A,key=lambda j: next(x for x in M[j] if a<x<b))
        pairs.update(tuple(sorted([x,y])) for x,y in zip(L,L[2:]))
    return pairs

def check(M):
    N=adjacent(M)
    R=exceptions(M,N)
    assert len(R)==sum(len(a)==1 for a in N)-2
    S=[{i} for i in range(len(M))]
    for i,j in R:
        assert S[i]!=S[j]
        C=S[i]|S[j]
        for k in C:S[k]=C
    for i,j in combinations(range(len(M)),2):
        a,b=M[i]; c,d=M[j]
        T=[x for k,x in enumerate(M) if k!=i and k!=j]
        candidates=[[(a,c),(b,d)],[(a,d),(b,c)]]
        xy=[T+Q for Q in candidates if tree(T+Q)]
        assert len(xy)==int((i,j) in R)
        if xy:
            Q=[tuple(sorted(x)) for x in xy[0][-2:]]
            assert not any(adjacent(Q))
    return len(R)
if __name__=='__main__':
    import sys
    for n in range(2,int(sys.argv[1]) + 1 if sys.argv[1:] else 8):
        r=[check(M) for M in pairing(list(range(2*n))) if tree(M)]
        print(n,len(r),sum(r),max(r),flush=True)
