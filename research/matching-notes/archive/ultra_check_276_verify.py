"""Round 276. Rational checks of the boundary constructions, not an ultraproduct test."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def reduce_matrix(rows,width=None):
    A=[list(map(Q,row)) for row in rows]
    k=0
    for j in range(len(A[0]) if width is None else width):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:
            continue
        A[k],A[i]=A[i],A[k]
        t=A[k][j]
        A[k]=[v/t for v in A[k]]
        for r in range(len(A)):
            if r!=k:
                A[r]=[v-A[r][j]*u for v,u in zip(A[r],A[k])]
        k+=1
    return k,A


def rank(M):
    return reduce_matrix(M)[0]


def pairing(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in B] for a in A]


def left(x,inv_r):
    return (1+x*inv_r,-inv_r,x,-1)


def right(y,inv_t):
    return (1,y,inv_t,y*inv_t)


def fibers():
    counts=[0,0,0]
    for alpha,s in product(map(Q,(2,3,5,11)),map(Q,(-3,1,7,13))):
        for x,y,r,t in product(map(Q,(-1,0,4)),map(Q,(1,6,8)),map(Q,(1,3)),map(Q,(2,4))):
            if alpha in (x,y):
                continue
            u,v=1/(r*(x-alpha)),1/(t*(y-alpha))
            a=left(x+s,1/r+s*u)
            b=right(y+s,1/t+s*v)
            assert pairing([a],[b])[0][0]==1+(x-y)*(1/r+1/t+s*(u+v))
            counts[0]+=1
        w=alpha-s
        L=[left(alpha,1/r) for r in map(Q,(1,2,5))]
        R=[right(alpha,1/t) for t in map(Q,(1,2,5))]
        LL=[left(w+s,1/r+s/(r*(w-alpha))) for r in map(Q,(1,2,5))]
        RR=[right(w+s,1/t+s/(t*(w-alpha))) for t in map(Q,(1,2,5))]
        assert (rank(L),rank(R),rank(LL),rank(RR))==(2,2,1,1)
        assert rank(L+LL)==rank(R+RR)==2
        assert rank(pairing(L,R))==rank(pairing(LL,RR))==1
        assert all(w+s-alpha==0 and r*(w-alpha)!=0 for r in (1,2,5))
        counts[1]+=1
    for a in range(1,11):
        P=[[x+2*y for y in (a,-a)] for x in (a,-a)]
        assert rank(P)==2 and P[0][0]*P[1][1]-P[0][1]*P[1][0]==-8*a*a
        counts[2]+=1
    print('identity / exceptional fiber / two-branch samples',counts)


def variable_width():
    rng=Random(276)
    checks=0
    for n in range(2,10):
        X=[[rng.randrange(-2,3)+10*n*(i==j) for j in range(n)] for i in range(n)]
        Z=[[Q(1+i*n+j) for j in range(n)] for i in range(n)]
        P=[[1/z for z in row] for row in Z]
        k,A=reduce_matrix([r+p for r,p in zip(X,P)],n)
        assert k==n
        Y=[[A[i][j+n] for i in range(n)] for j in range(n)]
        assert pairing(X,Y)==P
        assert [[1/z for z in row] for row in pairing(X,Y)]==Z
        checks+=n*n
    print('growing dimension, recovered entries',checks)


if __name__=='__main__':
    fibers()
    variable_width()

