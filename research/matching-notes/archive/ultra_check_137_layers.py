"""Independent shortest-vector, symmetry and cyclic matching checks."""
from itertools import combinations
from math import gcd
import pillow_layers as pl
from ultra_check_136_examples import disk,sizes,cuts

def valid(n,s,C):
    if not C.isdisjoint({0}) or not all(0<=x<n and n-x in C for x in C):return False
    for step in (1,s):
        r=[i for i in range(n) if i*step%n not in C]
        if any((b-a)%2==0 for a,b in zip(r,r[1:]+[n])):return False
    return True

def ranked(n):
    # Solve over the residue s instead of scanning b for each slope.
    ans={}
    for a in range(1,n,2):
        for b in range(1,n,2):
            t=gcd(b,n)
            if a%t:continue
            z=n//t
            x=(-a//t)*pow(b//t,-1,z)%z
            key=max(a,b),min(a,b)
            for i in range(t):
                y=x+i*z
                if gcd(y,n)!=1:continue
                for slope in (y,n-y):
                    if slope not in ans or ans[slope]>key:ans[slope]=key
    return ans

def check(nmax):
    slopes=evens=odd=0;eq=0
    for n in range(3,nmax+1,2):
        m=n//2
        best=ranked(n)
        for s in range(1,n):
            if gcd(n,s)>1:continue
            slopes+=1
            q,p,u,v=pl.winding(n,s)
            assert (q,p)==best[s]
            assert (q*u+p*v)%n==0
            assert 3*q<=n+4 and (2*q+p<=n or (n,q,p)==(5,3,1))
            eq+=3*q==n+4
            T=pl.shortest(n,s)
            assert (T is None)==(n==5 and s in (2,3))
            if T is not None:
                odd+=1
                assert len(T)==2*q and valid(n,s,T)
            B=pl.step_pair(n,s)
            assert sorted(B)==list(range(1,m+1))
            C=set()
            assert pl.even(n,s,0)==set()
            for h,(i,j) in enumerate(pl.even_chain(iter(B)),1):
                C.update((i,j,n-i,n-j))
                assert len(C)==4*h and valid(n,s,C)
                if n<=43 or h==m//2:assert C==pl.even(n,s,2*h)
                evens+=1
            assert len(C)==4*(m//2)
            if n<=39:
                for a in (s-n,s+2*n,s+n*10**150):
                    assert B==pl.step_pair(n,a) and T==pl.shortest(n,a)
                    assert (q,p,u,v)==pl.winding(n,a)
    print("slopes, positive even prefixes, odd, 3q=n+4",slopes,evens,odd,eq)

def attacks(word):
    m=len(word)
    assert disk(word)
    b=list(map(abs,word))
    edges=[(x,y) for x,y in zip(b,b[1:]) if abs(x-y)==1]
    def tiled(C,order):
        if order[-1] not in C:return False
        left=[x for x in order[:-1] if x in C]
        if len(left)%2:return False
        return all(order.index(v)==order.index(u)+1 for u,v in zip(left[::2],left[1::2]))
    A=list(range(1,m+1))
    for d in range(1,m,2):
        sols=[set(c) for c in combinations(A,d) if tiled(c,A) and tiled(c,b)]
        if sols:break
    assert sols and all(len(S&set(e))==1 for e in edges for S in sols)
    print("m, g, min, common, cuts and spectra",m,d,sols,edges,[(i,sizes(t)) for i,t in cuts(word)])
if __name__=='__main__':
    attacks((-1,-6,-10,9,4,-3,-8,11,7,2,-5))
    attacks((-1,-7,-11,10,4,-3,-9,-13,12,8,2,-6,5))
    check(201)

