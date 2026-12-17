"""Exact subdivision arithmetic for the grid of the review."""
from fractions import Fraction as F
q=F(1,10**5)
r=q/8
D=4
lam=q*q/(4*D)
for j in [3,4,17,123]:
    k=400000*j
    step=r/k
    assert step<lam/4 and j*step==lam/2
    assert 8*k*step==q and 1200000*k*step==F(3,2)
    assert (8*k)%j==0
    assert 2*(F(3,2)+q+r+(2*k-1)*step)<D
    assert q+lam<=64*q and lam<=r and 201*q<=F(1,8)
    assert (k-1)*step<r
    assert 130*q+F(1,100)<F(1,8)
    print("k",k,"unit",step,"h pairs",1200000*k,
          "I sub-blocks",8*k//j,"hits needed by rule",k)
