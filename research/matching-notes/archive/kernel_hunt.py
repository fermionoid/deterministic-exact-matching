"""Find paths with a chord matching and a high-nullity weighting."""
from itertools import combinations
from functools import lru_cache
from random import Random
from collections import Counter

def bits(x):
    while x:
        t=x&-x
        yield t.bit_length()-1
        x^=t

def rank2(a):
    B={}
    for x in a:
        while x and x.bit_length() in B:x^=B[x.bit_length()]
        if x:B[x.bit_length()]=x
    return len(B)

def blocks(M,L):
    n=len(M)*2
    V=(1<<n)-1
    adj=[set() for _ in range(n)]
    mate=[None]*n
    for u,v in M:mate[u]=v;mate[v]=u
    for i in bits(L):
        adj[i].add(i+1);adj[i+1].add(i)
    R=set()
    for a in range(n):
        u=mate[a]
        def go(v,H):
            for j in adj[v]:
                if j==a:
                    R.add(H);continue
                if H>>j&1:continue
                go(mate[j],H|(1<<j)|(1<<mate[j]))
        go(u,(1<<u)|(1<<a))
    @lru_cache(None)
    def pack(W):
        return max((1+pack(W^s) for s in R if s&W==s),default=0)
    return pack(V),len(R)

def vec(M,L):
    R=[0]*(2*len(M))
    for a,b in M:R[a]=1<<b;R[b]=1<<a
    for i in bits(L):
        R[i]^=1<<(i+1);R[i+1]^=1<<i
    return R

def enum(U):
    if not U:yield [];return
    a=next(bits(U))
    for b in bits(U^(1<<a)):
        if b==a+1:continue
        for L in enum(U^(1<<a)^(1<<b)):yield [(a,b)]+L

def hunt(n,it=5000,seed=667):
    R=Random(seed+n)
    V=(1<<n)-1
    L=V//2
    best=Counter()
    def ran():
        a=list(range(n))
        for _ in range(it):
            R.shuffle(a)
            M=[(min(x,y),max(x,y)) for x,y in zip(a[::2],a[1::2])]
            if any(b==a+1 for a,b in M):continue
            yield M
    for M in (ran() if it else enum(V)):
        k=(n-rank2(vec(M,L)))//2
        if k<2:continue
        p,z=blocks(M,L)
        best[k,p]+=1
        if k>p:
            print('success',n,M,L,k,p,z,flush=True)
            return
    print('miss',n,best,flush=True)
if __name__=='__main__':
    for n in [6,8,10,12,14,16,18,20,22,24]:hunt(n,0 if n<=12 else 30000)
