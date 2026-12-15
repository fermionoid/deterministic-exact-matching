"""Integral checks for laminar, factor-critical odd sets; half-integer samples integrate exactly."""
from random import Random
from collections import Counter
from itertools import product

def case(z,Y,counts):
    # F_i = {0..2i+2} with children F_(i-1) and two new leaves (three leaves at i=0).
    # Each new pair makes a triangle with 0.
    n=2*len(z)+1
    def delta(i):return 0 if i==0 else (i-1)//2
    def depth(i,j):return sum(z[delta(i):j])
    def lo(j):return min(Y[i]+depth(i,j) for i in range(2*j+3))
    assert all(Y[0]+Y[2*j+i]+depth(0,j)<=0 for j in range(len(z)) for i in (1,2))
    assert all(Y[2*j+1]+Y[2*j+2]<=0 for j in range(len(z)))
    def leaf(i,s):return int(2*Y[i]<-s)-int(2*Y[i]>s)
    def flower(j,r):
        if 2*(lo(j)+z[j])>r:return -1
        return children(j,r+2*z[j])
    def children(j,s):
        return (flower(j-1,s) if j else leaf(0,s))+leaf(2*j+1,s)+leaf(2*j+2,s)
    for j,v in enumerate(z):
        h=lo(j); ell=max(0,h+v)
        counts['flowers']+=1
        counts['closed' if h<=-v else 'mixed' if h<0 else 'nonnegative minimum']+=1
        top=max(map(abs,Y))+sum(z)+1
        S=sum(flower(j,2*t+1) for t in range(top))
        bound=-sum(Y[:2*j+3])-sum(z[:j+1])
        assert S<=bound
        counts['strict']+=S<bound
        correction=0
        for s in range(1,2*(v+ell),2):
            U=children(j,s)
            assert U>=int(2*h< -s)-int(2*h>s)
            correction+=U
        assert correction>=v-ell
        assert S==sum(children(j,2*t+1) for t in range(top))-ell-correction
def verify():
    count=Counter()
    for z in (1,2,4):
        for Y in product(range(-5,6),repeat=3):
            if max(sum(Y)-v for v in Y)<=0:case([z],Y,count)
    r=Random(61021)
    for _ in range(500):
        k=r.randrange(2,6);z=[r.randrange(1,6) for j in range(k)]
        Y=[r.randrange(-20,9)]
        for j in range(k):
            a=r.randint(-40,-Y[0]-sum(z[:j]))
            Y.extend([a,r.randint(-40,min(-a,-Y[0]-sum(z[:j])))])
        case(z,Y,count)
    print(count)
if __name__=='__main__':verify()

