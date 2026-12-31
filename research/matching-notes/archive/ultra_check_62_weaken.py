"""Nested odd cuts: counterexample to replacing (1) by max |H| <= eps.
All numbers in explicit calculations use unit z/2, where z=1/r.
"""
from fractions import Fraction as F
def check(r):
    n=2*r+1
    V=set(range(2*n))
    plus=[(i,i+1) for i in range(n)]
    minus=[((-i)%(2*n),(-i-1)%(2*n)) for i in range(n)]
    H={v:(3 if v>n else 1) for v in V}
    A=set(plus[::2]+minus[1::2]); C=set(plus[1::2]+minus[::2])
    N=set(plus[1::2]+minus[1::2])
    Z=[{v%(2*n) for v in range(-j,j+1)} for j in range(n)]
    total={};w={};price={}
    for j in range(n):
        for e in [plus[j],minus[j]]:
            i,k=e
            assert [t for t,S in enumerate(Z) if (i in S)!=(k in S)]==[j]
            b=H[i]+H[k]-2
            assert b>=0
            total[e]=b
            w[e]=2*(j%2)+b*(e in C)
            assert w[e]>=2*(j%2) and H[i]+H[k]-w[e]>=2*(1-j%2)
            if e in N:price[e]=b+2*(e==minus[j])
    assert all(len(set().union(*map(set,W)))==2*n and sum(total[e] for e in W)==4*r for W in [A,C])
    assert sum(H.values())-2*n==4*r
    vals=[sum(w[e] for e in W) for W in (A,N,C)]
    assert vals==[2*r,4*r,6*r]
    curr=vals[0]-w[plus[0]]
    for i in range(r):
        assert curr<vals[1]
        curr+=w[plus[2*i+1]]-w[plus[2*i+2]]
    assert curr==vals[1]
    R=sum(price.values());L=sum(price[e] for e in N-A)
    assert (R,L)==(6*r,0)
    return 'A,N,C,R,L', [F(v,2*r) for v in vals+[R,L]]
def full():
    D=2;eps=F(1,10**20*D**4);z=eps/2;r=1/z
    assert r.denominator==1 and 3*z/2<=eps
    assert 2*r*z==D and 3*r*z-D>4*eps and r*z>4*eps
    assert (2*r+1)*z>2*eps
    print('large instance r',r,'max H',3*z/2,'eps',eps)
if __name__=='__main__':
    for r in (2,9,50,200):print(r,check(r))
    full()

