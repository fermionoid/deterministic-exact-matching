"""Independent arithmetic checks for the succinct reduction and its iterable boundary."""
import robust_encoding as enc
from fractions import Fraction as F
from math import gcd,isqrt
from collections import Counter
from itertools import chain


def verify(m, small=False):
    r=m//2
    E=[(2*i,2*i+1,int(i<r)) for i in range(m)]
    E += [(1,0,E[0][2]), (1,0,1-E[0][2])]
    data=enc.make(m,E,r,tiny=small)
    d,q,j,t,b,c,E2=data
    assert all(d%i for i in range(2,isqrt(d)+1))
    assert d>max(17,m*(m+2)) and (-2*j)%d==m+1
    assert 2*j%d not in (0,1)
    assert all(b[i]+c[i]==q-2*m*(i==j) for i in range(d))
    assert all(b[i]==b[-i%d] and c[i]==c[(1-i)%d] for i in range(d))
    assert all(0<=v<=q and not v%2 for v in b+c)
    assert all(abs(v-q//2)<=2*m for v in b)
    n=d*q//2
    assert 3*t>n and 3*t<2*n and t%d==m*(m+1)+r
    for k in range(m+1):
        for red in range(k+1):
            assert ((red-2*j*k)%d==t%d)==(k==m and red==r)
    if small:
        out=list(enc.complete(data,tuple(range(m))))
        assert len(out)==n
        assert len({v for a,b,_ in out for v in (a,b)})==2*n
        assert sum(w for _,_,w in out)==t
        assert all(0<=i<d and 0<=u<q for a,b,w in out for i,u in (a,b))
        assert all(u!=v and (u[0]+v[0])%d==w for u,v,w in out[m:])
    else:
        l=d**4
        L=4*l
        K=16*L
        s=K+L
        M=5*s**3
        T=M+2*s**2+2
        B=T+2*s+2
        assert min(t,n-t)>s+F(n,16)+(K+1)*T
        assert 2*q-1>=(2*s+2)*M
        assert 2*(2*B*L+L*(L+1)//2)<q-1
        assert 2*d*d>(4*d*q).bit_length()
        assert q//2>=d-1
        for h in range(1,d):
            k=(t*pow(d,-1,h))%h if h>1 else 0
            assert 0<=k<=q//2 and (d*k-t)%h==0


def iterator():
    for tiny in (True,False):
        data=enc.make(1,[(0,1,1)],1,tiny=tiny)
        gt=enc.complete(data,(0,))
        bad=enc.complete(data,iter([0]))
        first=next(gt)
        other=next(bad)
        print('tiny',tiny,'q',data[1],'target',data[3],'first',first,'iterator first',other)
        assert first==((18,0),(18,1),1)
        assert other==((0,0),(0,1),0)
        if tiny:
            M=list(chain([first],gt))
            Y=list(chain([other],bad))
            assert (len(M),len(Y))==(190,189)
            assert {v for a,b,w in M for v in [a,b]}-{v for a,b,w in Y for v in [a,b]}=={(18,0),(18,1)}
            print('lengths',len(M),len(Y),'reds',sum(e[-1] for e in M),sum(e[-1] for e in Y))


if __name__=='__main__':
    for m in range(1,81):
        verify(m)
    for m in range(1,14):
        verify(m,True)
    iterator()
