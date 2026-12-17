"""Expand the six-row identity over Z and test a large-degree determinant family."""
from itertools import combinations,product
from collections import Counter
from functools import lru_cache

def triangle():
    # Interleaved x0,y0,x1,y1,x2,y2. Track the off-diagonal c_ij factors.
    def expansion(I,m=(),sign=1):
        if not I:
            yield tuple(sorted(m)),sign
            return
        a=I[0]
        for j,b in enumerate(I[1:],1):
            i,k=a//2,b//2
            if i==k:continue
            t=m+((('b',i,k),))+((('c',i,k),) if a%2 else ())+((('c',k,i),) if b%2 else ())
            yield from expansion(I[1:j]+I[j+1:],t,sign*(-1)**(j-1))
    pf=Counter()
    for monomial,sign in expansion(tuple(range(6))):pf[monomial]+=sign
    expected=Counter()
    for a,b,c in product(range(2),repeat=3):
        terms=[('b',i,j) for i,j in combinations(range(3),2)]
        terms.extend([('c',0,1+a),('c',1,2*b),('c',2,c)])
        expected[tuple(sorted(terms))]+=(-1)**(a+b+c)
    assert len(pf)==len(expected)==8
    sign=pf[min(pf)]*expected[min(pf)]
    assert sign in (1,-1) and all(pf[key]==sign*v for key,v in expected.items())
    print('Pfaffian terms',len(pf),'overall sign',sign)

def chain(m):
    # vertex indices: u0,v0,...,um,vm,x1,y1,x2,y2
    N=2*m+6; U=N-4
    x,y,z,t=range(U,N)
    F={(2*j,2*j+1) for j in range(m+1)}
    M=F|{(x,y),(z,t)}
    E=M|{(2*i+1,2*i+2) for i in range(1,m)}
    E|={(2,x),(2,z),(U-1,y),(U-1,t),(0,x),(1,y)}
    assert all(i<j for i,j in E)
    @lru_cache(None)
    def pm(W):
        if not W:return (frozenset(),)
        i=min(W)
        return tuple(L|{(i,j)} for j in sorted(W) if (i,j) in E for L in pm(W-{i,j}))
    V=frozenset(range(N));H=frozenset(range(U))
    assert pm(H)==(F,)
    assert all(len(pm(V-{a,b}))>1 for a,b in M)
    assert all(Q==M or F-Q for Q in pm(V))
    degrees=[]
    for a in (x,y):
        for b in (z,t):
            degrees.append([len(F-Q) for Q in pm(H|{a,b})])
    assert degrees==[[],[m],[m],[]]
    print('D',m+1,'orders',degrees,'det',2*m)
if __name__=='__main__':
    triangle()
    for m in (1,2,3,5,10,25):chain(m)

