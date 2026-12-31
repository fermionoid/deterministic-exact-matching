"""Integer-only checks. Test the actual signed cofactors, not a rank-factorization oracle."""
from itertools import combinations
from functools import lru_cache
from math import factorial
from random import Random

def det(a):
    n=len(a)
    b=[row[:] for row in a]
    sign=1
    den=1
    for k in range(n-1):
        if not b[k][k]:
            h=next((h for h in range(k+1,n) if b[h][k]),None)
            if h is None:return 0
            b[k],b[h]=b[h],b[k]
            sign=-sign
        u=b[k][k]
        for i in range(k+1,n):
            x=b[i][k]
            for j in range(k+1,n):
                b[i][j],rem=divmod(b[i][j]*u-x*b[k][j],den)
                assert not rem
        den=u
    return sign*b[-1][-1]

def cyclic(K):
    R=K+1
    n=2*R
    L=K+2
    N=n*L
    s=(1-R)%3
    fac=factorial(2*n)
    c=[[fac//(i+j+1) for j in range(n)] for i in range(n)]
    A=[[0]*N for _ in range(N)]
    for i in range(N):
        t,x=divmod(i,n)
        for j in range(N):
            q,y=divmod(j,n)
            if t==q:
                A[i][j]=sum(c[x][h]*c[R+h][y] for h in range(R))
            if q==(t+1)%L:
                A[i][j]=sum(c[x][R+h]*c[h][y] for h in range(R))
    edges=[(i,j) for i in range(N) for j in range(N) if A[i][j]]
    def seam(i,j):return i<n and n<=j<2*n
    def one(S):
        rows={i for i,j in S}
        cols={j for i,j in S}
        assert len(rows)==len(cols)==len(S)
        f=sum(seam(i,j) for i,j in S)
        aa=[[A[i][j] for j in range(N) if j not in cols] for i in range(N) if i not in rows]
        coef=det(aa)
        assert coef!=0
        for z in range(n+1):
            if z==1:continue
            b=[[A[i][j]*(z if seam(i,j) else 1) for j in range(N) if j not in cols] for i in range(N) if i not in rows]
            assert det(b)==coef*z**(R-f)
        assert (R+s)%3==1
    # true target uses exactly R-1 outgoing arcs from each part
    M=[(i,(i+n)%N if i%n<R-1 else i) for i in range(N)]
    assert all(A[i][j] for i,j in M) and len({j for i,j in M})==N
    assert (s+sum(seam(i,j) for i,j in M))%3==0
    cases={()}
    if K==1:
        for r in (1,2):
            for S in combinations(edges,r):
                if len({i for i,j in S})==len({j for i,j in S})==r:cases.add(S)
    else:
        rng=Random(K)
        for t in range(L):
            for shift in [0,1]:
                cases.add(tuple((t*n+i,((t+shift)%L)*n+i) for i in range(R)))
        for r in range(1,R+1):
            for _ in range(8):
                used=[]
                while len(used)<r:
                    i,j=rng.choice(edges)
                    if all(i!=x and j!=y for x,y in used):used.append((i,j))
                cases.add(tuple(used))
    for S in sorted(cases):one(S)
    # a strong deletion test that fails on this family
    keepcols=[j for j in range(N) if j!=2*n]
    assert det([[A[i][j] for j in keepcols] for i in range(1,N)])==0
    # row 0, column 2n deleted: the two arcs n->n and 2n->2n cannot both be used.
    # Use a shifted diagonal in layers 2,...,L-1 to route to column 0.
    J=[(i,(i+n)%N if i>=2*n and i%n==0 else i) for i in range(1,N)]
    assert all(A[i][j] for i,j in J) and sorted(j for i,j in J)==keepcols
    print("cyclic",K,N,len(edges),"cofactors",len(cases),"strong deletion fails",flush=True)

def complete():
    @lru_cache(None)
    def pf(V):
        if not V:return (1,0,0,0,0,0)
        out=[0]*6
        for j in range(1,len(V)):
            for k,w in enumerate(pf(V[1:j]+V[j+1:])):
                if w:out[k+(V[j]<5)]+=w*(-1)**(j+1)
        return tuple(out)
    for mask in range(1<<10):
        V=tuple(i for i in range(10) if mask>>i&1)
        if len(V)%2:continue
        r=sum(x<5 for x in V)//2
        assert pf(V)==tuple(int(i==r) for i in range(6))
    choices=[0]*6
    def rec(V,t):
        if not V:
            choices[t]+=1
            return
        for j in range(1,len(V)):rec(V[1:j]+V[j+1:],t+(V[j]<5))
    rec(tuple(range(10)),0)
    assert choices[:3]==[120,600,225]
    levels=[0]*6
    def inspect(V,last,t,d):
        levels[d]+=1
        val=sum(w for i,w in enumerate(pf(V)) if (i+t)%3==0)
        if d<=3:assert not val
        if d==4:return
        for a,b in combinations(V,2):
            if a>last:inspect(tuple(i for i in V if i not in (a,b)),a,t+(b<5),d+1)
    inspect(tuple(range(10)),-1,0,0)
    assert pf((4,9))[0]==1
    print("K10 all even subsets, counts",choices[:3],"partial matchings",levels[:5],flush=True)

if __name__=="__main__":
    complete()
    for k in [1,2,3]:cyclic(k)

