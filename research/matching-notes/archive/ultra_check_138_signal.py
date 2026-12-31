"""Independent integer circulant checks of the signed counts and two-point signals."""
from math import gcd

def values(D,s,d):
    def diff(f,x):
        return [f[(r-x)%D]-f[(r+x)%D] for r in range(D)]
    powers=[[1]+[0]*(D-1)]
    P=[1]
    for j in range(1,d+1):
        powers.append(diff(diff(powers[-1],s),1))
        h=-D*sum(P[j-i]*powers[i][0] for i in range(1,j+1))
        assert h%(2*j)==0
        P.append(h//(2*j))
    def pair(r):
        c0=[v[0] for v in powers]
        cr=[v[r] for v in powers]
        a=[v[(r-1)%D]-v[(r+1)%D] for v in powers]
        b=[v[(r-s)%D]-v[(r+s)%D] for v in powers]
        def mul(u,v,j):
            return sum(u[i]*v[j-i] for i in range(j+1))
        return sum(P[d-j]*(mul(c0,c0,j)-mul(cr,cr,j)+mul(a,b,j-1)) for j in range(d+1))
    return P[-1],pair

if __name__=='__main__':
    for q in range(5,42,2):
        if q%3==0:continue
        D=q*(q+2)
        p,f=values(D,q+3,q+2)
        assert p==0 and f(1)==2*q-6
    print("family checked q=5..41 odd, 3 not dividing q")
    for D,s,k in ((25,4,7),(49,5,5),(41,9,7),(487,124,5)):
        d=(D-k)//2
        for x in sorted({s,D-s,pow(s,-1,D),-pow(s,-1,D)%D}):
            p,f=values(D,x,d)
            assert not p
            print("D,s,k,P,H1,Hs",D,x,k,p,f(1),f(x))

