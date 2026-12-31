"""Exact finite tests for ordered_links, freely oriented F traversals."""
from itertools import permutations, product
import sys
sys.setrecursionlimit(max(sys.getrecursionlimit(),4000))
from functools import lru_cache
from collections import Counter
def expand(P):
    return tuple(y for k in P for y in ((2*k,2*k+1) if k>=0 else (2*~k+1,2*~k)))
def check(paths,C):
    n=len(paths)
    V=sorted(set(v for P in paths for v in P))
    # U relabelled consecutively
    N=len(V); assert V==list(range(N)) and N%2==0
    a=[0]*(N+2*n)
    for u in range(0,N,2):a[u]=1<<(u+1);a[u+1]=1<<u
    for i,P in enumerate(paths):
        S=(N+2*i,)+P+(N+2*i+1,)
        assert len(set(S))==len(S) and all(S[j]^1==S[j+1] for j in range(1,len(P),2))
        for j in range(0,len(S),2):
            u,v=S[j:j+2];a[u]|=1<<v;a[v]|=1<<u
    @lru_cache(None)
    def pm(x):
        if not x:return 1
        k=x&-x; t=x^k
        y=a[k.bit_length()-1]&t
        m=0
        while y:
            z=y&-y;y^=z
            m+=pm(t^z)
            if m>1:return 2
        return m
    C['cases']+=1
    U=(1<<N)-1
    if pm(U)!=1:return
    C['unique']+=1
    if any(pm(U|(1<<(N+2*i))|(2<<(N+2*j))) for i in range(n) for j in range(i+1,n)):return
    C['ordered']+=1
    for i,P in enumerate(paths):
        K=[j for v in P[::2] for j,Q in enumerate(paths) if j!=i and v in Q]
        assert K==sorted(K),(i,K,paths)
        for j,Q in enumerate(paths):
            if i<=j:continue
            A=[v for v in Q[::2] if v in P]
            B=[v for v in P[1::2][::-1] if v in Q]
            if A:
                assert A[0] in B and B[0] in A,(A,B,paths)
                C['links']+=1
                if len(A)>1:C['repeated']+=1
    trip=Counter(v//2 for P in paths for v in P[::2])
    assert max(trip.values(),default=0)<=2
def sample(C):
    from random import Random
    rng=Random(748)
    # Explicit families with repeated common pairs in a block
    for n in (3,4,6,8,12,20):
        for rep in range(6):
            m=0;J=[[] for _ in range(n)]
            for i in range(n):
                for j in range(i+1,n):
                    p=list(range(m,m+1+rng.randrange(4)))
                    m+=len(p)
                    J[i].extend(p);J[j].extend(~u for u in p[::-1])
            b=C['ordered']
            check(list(map(expand,J)),C)
            assert C['ordered']==b+1
if __name__=='__main__':
    C=Counter()
    for u,v,w in ((1,1,1),(2,1,1),(1,2,1),(1,1,2),(2,2,1),(2,1,2),(1,2,2)):
        I=list(range(u));J=list(range(u,u+v));K=list(range(u+v,u+v+w))
        for bits in product((0,1),repeat=u+v+w):
            f=lambda t:[i if not bits[i] else ~i for i in t]
            for A in permutations(I+J):
                for B in permutations(f(I)+K):
                    for D in permutations(f(J+K)):
                        check(list(map(expand,[A,B,D])),C)
    for m in range(1,4):
        for B in permutations(range(m)):
            for D in permutations(range(m)):
                for s in product((0,1),repeat=2*m):
                    check([expand(range(m)),expand([t if not s[j] else ~t for j,t in enumerate(B)]),expand([t if not s[m+j] else ~t for j,t in enumerate(D)])],C)
    print(C,flush=True)
    sample(C);print(C)
