"""Evaluate exact Pfaffian coefficient identities for selected odd cycles."""
from functools import lru_cache
from itertools import combinations,permutations
from random import Random
from math import prod

def zero(n):return [[0]*n for _ in range(n)]
def tr(U):return list(map(list,zip(*U)))
def mul(U,V):
    W=tr(V)
    return [[sum(x*y for x,y in zip(a,b)) for b in W] for a in U]
def skew(M):
    return all(x==-y for a,b in zip(M,tr(M)) for x,y in zip(a,b))
def rank(rows,p=1000003):
    piv={}
    for R in rows:
        x=[j%p for j in R]
        for i in range(len(x)):
            a=x[i]
            if a:
                if i not in piv:
                    b=pow(a,-1,p)
                    piv[i]=[y*b%p for y in x];break
                x=[(u-a*v)%p for u,v in zip(x,piv[i])]
    return len(piv)
def cycle(P):
    n=len(P)
    A=zero(n)
    for i,j in zip(P,P[1:]+P[:1]):A[i][j]=1;A[j][i]=-1
    return A
def pf(A):
    @lru_cache(None)
    def f(v):
        if not v:return 1
        return sum((-1)**(i-1)*A[v[0]][v[i]]*f(v[1:i]+v[i+1:])
                   for i in range(1,len(v)) if A[v[0]][v[i]])
    return f
def eq(A,B,x):
    n=len(x)
    for i in range(n):
        a=[0]*(n*n);b=a[:]
        for j in range(n):a[i*n+j]=b[j*n+i]=1
        yield a;yield b
        for j in range(i,n):
            a=[0]*(n*n);b=a[:]
            for h in range(n):
                a[i*n+h]+=x[h]*A[h][j]
                a[j*n+h]+=x[h]*A[h][i]
                b[h*n+j]+=B[i][h]*x[h]
                b[h*n+i]+=B[j][h]*x[h]
            yield a;yield b

def check(P):
    n=len(P);m=n//2
    I=tuple(range(n))
    A=cycle(I);B=cycle(P)
    a=pf(A);b=pf(B)
    x=[(i+1)**3+7*i+1 for i in I]
    X=zero(n)
    for i in I:X[i][i]=x[i]
    L=mul(A,mul(X,mul(B,X)))
    powers=[None,L]
    degrees=[];C=[1]
    assert rank(eq(A,B,x))==n*n-m
    for d in range(1,m+1):
        G=zero(n)
        for R in combinations(I,2*d-1):
            left=[i for i in I if i not in R]
            def v(f):
                return [(i,y) for i in left if (y:=f((i,)+R))]
            u=v(a)
            if not u:continue
            w=v(b)
            if not w:continue
            assert len(u)==len(w)==2 and sum(y for _,y in u)==sum(y for _,y in w)==0
            t=prod(x[i] for i in R)
            for i,y in u:
                for j,z in w:G[i][j]+=t*y*z
        assert not any(map(sum,G)) and not any(map(sum,tr(G)))
        assert skew(mul(G,mul(X,A))) and skew(mul(mul(B,X),G))
        if d>1:powers.append(mul(powers[d-1],L))
        assert all(G[i][j]*x[j]==-sum(C[d-q]*powers[q][i][j] for q in range(1,d+1))
                   for i in I for j in I)
        degrees.append(G)
        C.append(sum(a(S)*b(S)*prod(x[i] for i in S) for S in combinations(I,2*d)))
    for j in I:assert rank([tr(G)[j] for G in degrees])==m
    assert abs(C[m])==sum(prod(x[v] for v in I if v!=i) for i in I)

if __name__=='__main__':
    rng=Random(126)
    for n in (3,5,7,9,11,15):
        if n<=7:
            P=[(0,)+p for p in permutations(range(1,n)) if p[0]<p[-1]]
        elif n==15:P=[tuple(i*4%n for i in range(n))]
        else:P=[tuple(rng.sample(range(n),n)) for _ in range(10)]
        for p in P:check(p)
        print(n,len(P),"matrix tests OK")

