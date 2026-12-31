"""Low-rank example with simultaneous free SCCs and positive cycles.
Independent assembly of G0 and the positive coefficients, using modular arithmetic.
"""
from random import Random
from itertools import product
from collections import defaultdict
rng=Random(105)
P=1000000007
def inv(a):return pow(a,-1,P)
def rank(A):
    D={}
    for v in A:
        r=v[:]
        for j,row in D.items():
            if r[j]:
                r=[(x-r[j]*y)%P for x,y in zip(r,row)]
        if not any(r):continue
        i=next(t for t,x in enumerate(r) if x)
        c=inv(r[i])
        D[i]=[c*x%P for x in r]
    return len(D)

def check(k,h):
    a=k//2+1
    n=k+1-a
    words=[''.join(x) for x in product("01",repeat=n)]
    def sample():return rng.randrange(1,P)
    def sib(w):return w[:-1]+str(1-int(w[-1]))
    V={}
    E=[]
    def put(u,v,c):
        for w in [u,v]:
            if w not in V:V[w]=len(V)
        x=sample()
        E.append((V[u],V[v],c,x))
        return x
    U,D,S={},{},{}
    def up(w):return ('L',w,0) if len(w)==n else ('U',w)
    def down(w):return 'D',w
    for i in range(1,n+1):
        for p in product("01",repeat=i):
            w=''.join(p)
            U[w]=put(up(w),up(w[:-1]),1)
            D[w]=put(down(w[:-1]),down(w),0)
            S[w]=put(up(w),down(sib(w)),0)
    T,F={},{}
    for w in words:
        T[w]=1
        if k:
            path=[down(w)]+[('g',w,j) for j in range(a-1)]+[up(w)]
            for p,q in zip(path,path[1:]):T[w]=T[w]*put(p,q,1)%P
        for i in range(h):
            F[w,i]=put(('L',w,i),('L',w,(i+1)%h),0)
    def weight(xs):
        z=1
        for x in xs:z=z*x%P
        return z
    def P0(w):return weight(U[w[:i]] for i in range(1,len(w)+1))
    def local(w,i,j):
        numerator=weight(F[w,(i+t)%h] for t in range((j-i)%h))
        return numerator*inv((1-weight(F[w,t] for t in range(h)))%P)%P
    def coeff(w,l):
        v=sib(w[:n-l])
        return P0(v)*inv(weight([S[v],T[w],P0(w)]+
                                 [D[w[:t]] for t in range(n-l+1,n+1)]))%P
    # Compute the transfer coefficients with no assumed decomposition of walks.
    Y=[(w,i) for w in words for i in range(h)]
    N=len(V);W=len(Y)
    A=[[int(i==j) for j in range(N)]+[int(i==V['L',w,j]) for w,j in Y] for i in range(N)]
    for i,j,c,x in E:
        if not c:A[i][j]=(A[i][j]-x)%P
    inverse=[]
    for i in range(N):
        j=next(q for q in range(i,N) if A[q][i])
        A[i],A[j]=A[j],A[i]
        t=inv(A[i][i])
        A[i]=[x*t%P for x in A[i]]
        inverse.append((i,j,t))
        for j in range(N):
            if j!=i and A[j][i]:
                w=A[j][i]
                inverse.append((i,j,w,1))
                A[j]=[(x-w*y)%P for x,y in zip(A[j],A[i])]
    G=[row[N:] for row in A]
    M=[[0]*W for _ in Y];ranks=[]
    for l in range(k+1):
        if l:
            R=[[0]*W for i in range(N)]
            for i,j,c,x in E:
                if c:R[i]=[(y+x*z)%P for y,z in zip(R[i],G[j])]
            for op in inverse:
                i,j,t=op[:3]
                if len(op)==3:
                    R[i],R[j]=R[j],R[i]
                    R[i]=[x*t%P for x in R[i]]
                else:R[j]=[(x-t*y)%P for x,y in zip(R[j],R[i])]
            G=R
        B=[]
        for p,(u,i) in enumerate(Y):
            row=[]
            for q,(w,j) in enumerate(Y):
                if not l:z=inv(local(u,i,j))
                elif l<a:z=0
                else:z=coeff(w,l-a)*inv(local(u,i,0)*local(w,0,j)%P)%P
                row.append(z)
                M[p][q]=(M[p][q]+z*G[V['L',u,i]][q])%P
            B.append(row)
        ranks.append(rank(B))
    assert ranks[0]<=h and max([0]+ranks[1:])<=1
    assert M==[[P0(u)*inv(P0(w))%P for w,j in Y] for u,i in Y]
    assert rank(M)==1
    print("k,h,N,coefficient ranks",k,h,W,ranks)

if __name__=="__main__":
    for k in range(7):
        for h in (1,3,5):check(k,h)

