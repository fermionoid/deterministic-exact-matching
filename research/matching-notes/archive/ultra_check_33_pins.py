"""Exact DP oracle for the pin/deletion lists. Assumes Y positions are edges n through 2n-1."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
from random import Random

def circle(n,k):
    return [(2*i,2*((i+d)%n)+1,(1-d if d<0 else d),int(i+d<0 or i+d>=n))
            for d in [0,1]+list(range(-1,-k-1,-1)) for i in range(n)]

def oracle(N,E):
    adj=[[] for _ in range(N)]
    for j,(a,b,c,p) in enumerate(E):
        adj[a].append((b,c,j));adj[b].append((a,c,j))
    @lru_cache(None)
    def minimum(V):
        if not V:return 0,0
        a=(V&-V).bit_length()-1;V^=1<<a
        best=None
        for b,c,j in adj[a]:
            if V>>b&1:
                t=minimum(V^(1<<b))
                if t:
                    new=t[0]+c,t[1]|(1<<j)
                    if best is None or new<best:best=new
        return best
    return minimum

def runmax(x,n):
    return max((d for d in range(1,n+1) if (1<<d)-1<=x and
                any(((x|(x<<n))>>i)&((1<<d)-1)==(1<<d)-1 for i in range(n))),default=0)

def pins(N,E,n,k,holes=True):
    V=(1<<N)-1
    edge=[(1<<a)|(1<<b) for a,b,*_ in E]
    opt=oracle(N,E)
    mask=(1<<n)-1
    A={1<<i for i in range(n)}
    count=0
    # Eliminate F first, then enumerate deleted vertices disjoint from F.
    for r in range(k+1):
        for F in combinations(range(len(E)),r):
            rem=V
            for j in F:rem&=~edge[j]
            if rem.bit_count()!=N-2*r:continue
            fixed=sum(1<<j for j in F)
            live=[u for u in range(N) if rem>>u&1]
            for b in range(0,(2*k if holes else 0)+1,2):
                for S in combinations(live,b):
                    W=rem^sum(1<<u for u in S)
                    M=opt(W)
                    if M is None:continue
                    A.add(((fixed|M[1])>>n)&mask)
                    count+=1
    graph=[0]*n
    for x in A:
        for i in range(n):
            j=i
            for _ in range(n):
                if not x>>j&1:break
                graph[i]|=1<<j;graph[j]|=1<<i
                j=(j+1)%n
    @lru_cache(None)
    def sep(U):
        if not U:return ()
        i=(U&-U).bit_length()-1
        return max(sep(U^(1<<i)),(i,)+sep(U&~graph[i]),key=len)
    return count,max(runmax(x,n) for x in A),sep(mask),A

def verify():
    for k,n in ((1,8),(1,11),(2,12),(3,16)):
        E=circle(n,k);N=2*n
        res=pins(N,E,n,k,False)
        assert res[1]==k and len(res[2])==n//k
        print('fix only',n,k,res[:3],flush=True)
        if k==1:
            z=pins(N,E,n,k,True)
            assert len(z[2])==1
            print('holes+pins',n,k,z[:3],flush=True)
        # Test just deletion of the two boundary vertices for any pair.
        allowed=oracle(N,E)
        for i in range(n):
            for length in range(1,n//2+2):
                h0=2*i+1;h1=2*((i+length)%n)
                sol=allowed(((1<<N)-1)^(1<<h0)^(1<<h1))
                edges=sum(1<<(n+(i+r)%n) for r in range(length))
                assert sol[0]==length and sol[1]&edges==edges
        print('all short arcs',n,k,flush=True)
        allowed.cache_clear()

if __name__=='__main__':verify()
