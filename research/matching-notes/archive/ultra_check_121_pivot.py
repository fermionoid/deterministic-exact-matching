"""Certify the actual default pivot choices WITHOUT computing 190+ dense rational ranks."""
import numpy as np
import paired_ridges as f
from ultra_check_121_family import build,shortest,mixed
from ultra_check_121_mod import certify,p

def check(s):
    U,V=build(s)
    D=len(U)
    ren={v:i for i,v in enumerate(U)}
    pi=tuple(ren[v] for v in V)
    L=tuple(range(D))
    a,b=f.starting_weights(L,pi)
    big={tuple(sorted((U[i],U[j]))):w for (i,j),w in a.items() if w!=1}
    print('s,pivot,initial powers',s,U[0],[(e,v.bit_length()-1) for e,v in big.items()])
    assert not any(w!=1 for w in b.values())
    expected={2:{(12,15):2**175,(14,17):2**30},3:{(12,15):2**269}}
    assert big==expected[s]
    assert all(not (v<30*s and v%30<7) for e in big for v in e)
    A=f.matrix(L,a,1)
    B=f.matrix(pi,b,1)
    d=2*s
    c,G=f.compute(A,B,[1]*D,d)
    assert c==[1]+[0]*d and all(G[-1][i][i]==0 for i in L)
    assert any(any(row) for row in G[-1])
    solutions=shortest(s,(U,V))
    assert len(solutions)==2**s
    counts=mixed(s,(U,V),solutions)
    def verify(j,M,order):
        if j<=d:
            P=np.array([[x%p for x in row] for row in G[j-1]],dtype=np.int64)
            assert np.array_equal(P,M[np.ix_(order,order)])
    coeffs,bad=certify(s,big,verify)
    assert not bad and coeffs[:d+1]==c
    print('solutions,mixed supports',len(solutions),counts)
if __name__=='__main__':
    check(2)
    check(3)

