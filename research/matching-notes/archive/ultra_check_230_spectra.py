"""Test an exact necessary and sufficient condition for whole-layer zero.
Use integral weights for eliminations, then a tensor recursively for any surviving hit."""
from itertools import combinations
from random import Random
from collections import Counter
from functools import lru_cache
from math import comb
R=Random(230)
W=[(R.randint(1,2**33),R.randint(1,2**33))for _ in range(30)]


def step(c,u,v,k):
    l=len(c);a,b=W[k]
    p=[0]*v+list(c)+[0]*v
    return [a*(p[i+v]-p[i])+b*(p[i+v-u]-p[i]) for i in range(l+v)]


def full(s,d):
    @lru_cache(None)
    def rec(j,t):
        if t<0:return 0
        if not j:return int(t==0)
        u,v=s[j-1]
        def diff(a,b):
            if a==b:return 0
            if j==1:return a-b
            return tuple(x-y for x,y in zip(a or (0,)*(1<<(j-1)),b or (0,)*(1<<(j-1))))
        x=diff(rec(j-1,t),rec(j-1,t-v))
        y=diff(rec(j-1,t-u),rec(j-1,t-v))
        if j==1:return (x,y)
        return (x or (0,)*(1<<(j-1)))+(y or (0,)*(1<<(j-1)))
    return any(rec(len(s),d))


def run(D,nmax):
    count=Counter()
    def rec(c,mask,A,l):
        for j in range(l,len(D)):
            u,v=D[j]
            r=step(c,u,v,len(A))
            w=mask | mask<<u | mask<<v
            s=A+((u,v),)
            count[len(s)]+=1
            for i,x in enumerate(r):
                if x==0 and w>>i&1 and not full(s,i):
                    print("dead",s,i);raise SystemExit()
            if len(s)<nmax:rec(r,w,s,j)
    rec([1],1,(),0)
    print(count)
if __name__=='__main__':
    run(list(combinations(range(1,8),2)),6)
    run([(j,2*j) for j in range(1,10)],10)

