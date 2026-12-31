"""Countertests for stronger variants. No dependency on project code."""
from itertools import combinations
from operator import xor
from functools import reduce
from math import comb


def rank(V):
    W={}
    for x in V:
        while x and x.bit_length() in W:
            x ^= W[x.bit_length()]
        if x:
            W[x.bit_length()]=x
    return len(W)


def test(X,h,selected,count):
    n=len(X)//2
    b=rank(x^X[0] for x in X)-n
    assert len(set(X))==len(X)
    Y=reduce(xor,(X[i] for i in selected),0)
    ans=[S for S in combinations(range(2*n),n) if reduce(xor,(X[i] for i in S),0)==Y]
    assert len(ans)==count
    assert all(sum((2*i in S)==(2*i+1 in S) for i in range(n))==h for S in ans)
    assert rank([X[i]^X[i+1] for i in range(0,2*n,2)])==n-int(count==2)
    print("n",n,"b",b,"minimum h",h,"solutions",len(ans))


for h in (4,6,8,10):
    X=[0]+[1<<i for i in range(2*h-1)]
    test(X,h,range(h,2*h),1)
    Z=X[:-1]+[(1<<(2*h-2))-1]
    test(Z,h,range(h,2*h),2)
    if h<=8:
        w=min(3,2**(h-1)-h)
        add=[i for i in range(1<<(h-1)) if i.bit_count()>=2][:w]
        P=X+[x for j,u in enumerate(add) for x in (u,1<<(2*h-1+j))]
        test(P,h,list(range(h,2*h))+list(range(2*h+1,len(P),2)),1)
for p in (4,8,16,32,64,128):
    # T=(1,...,1), h=p-1, C=0. Only zero support has p|g.
    assert sum(comb(p-1,i) for i in range(0,p,2) if i%p==0)==1
    assert sum(comb(p-1,i) for i in range(0,p,2))==1<<(p-2)
print("p-2 is attained at every tested power")
