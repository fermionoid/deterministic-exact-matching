"""Specialization traps. Two actually arise at p=0, u=1 with the prescribed powers."""
from ultra_check_120_run import *
from ultra_check_120_id import checkdiag
from math import prod

def check(A,B,V,W,x,i):
    n=len(V)
    m=n//2
    c,G=checkdiag(A,B,x,(V,W))
    g=[0]+[Z[i][i] for Z in G[1:]]
    a,b=ker(A),ker(B)
    print('B, i, c, gi, gcd degree, squarefree',W,i,c,g,gcddeg(c,g),good(c))
    for j in V:
        if j==i: continue
        y=x[:]
        y[j]+=1
        P,H,_=trace_formula(A,B,diag(y))
        gh=[0]+[Z[j][j] for Z in G[1:]]
        assert P==[s+t for s,t in zip(c,gh)]
        mixed=H[-1][i][i]-g[-1]
        assert g[-1]*gh[-1]-c[-1]*mixed==a[i]*b[i]*a[j]*b[j]*prod(
            x[u]**2 for u in V if u!=i and u!=j)
    return c,G,g

if __name__=='__main__':
    V=tuple(range(9))
    x=[1]*9
    W=(0,1,2,4,8,6,3,7,5)
    c,G,g=check(cycle(V),cycle(W),V,W,x,1)
    assert c==[1,2,-5,-6,9] and not good(c)
    for W,i in [((0,1,4,2,6,7,3,5,8),5),((0,1,3,7,4,5,2,6,8),0)]:
        A,B=choose(V,W,0)
        assert A[1][2]==16 and all(A[u][v]<=1 for u in V for v in V if (u,v)!=(1,2))
        assert B==cycle(W)
        c,G,g=check(A,B,V,W,x,i)
        assert good(c)
        if i==5:
            assert gcddeg(c,g)==1 and all(sum(v*(-1)**j for j,v in enumerate(F))==0 for F in [c,g])
        else:
            assert gcddeg(c,g)==0 and not full(G)
            assert sum(v*(-1)**j*3**(4-j) for j,v in enumerate(c))==0
            assert gcddeg(c,c[:2])==1
        y,H=specialize(A,B,i)
        assert y==[2]+[1]*8 and full(H)
        C,T,Q=check(A,B,V,W,y,i)
        print('cofactors before and after',*[ [det([r[1:] for r in Z[1:]]) for Z in M[1:]]
                                              for M in [G,H]])
        for d in range(1,5): extract(V,W,A,B,y,H,d)
    print(dict(stats))

