"""Explore the number of holes exposing an interior cost."""
from functools import lru_cache
from itertools import combinations
from random import Random

def profile(n,E):
    adj=[[] for _ in range(n)]
    for u,v,c in E:
        adj[u].append((v,c))
        adj[v].append((u,c))
    @lru_cache(None)
    def go(S):
        if not S:return 1
        i=(S&-S).bit_length()-1
        rest=S^(1<<i)
        val=0
        for j,c in adj[i]:
            if rest>>j&1:val|=go(rest^(1<<j))<<c
        return val
    full=(1<<n)-1
    F=[go(full^(1<<i)) for i in range(n)]
    go.cache_clear()
    if any(not F[i] and not any(F[j] for j,c in adj[i]) for i in range(n)):return
    return F

def pc(n):return bin(n).count("1")
def best(F):
    for t in range(1,max(f.bit_length() for f in F)-1):
        B=[i for i,x in enumerate(F) if x>>t&1]
        r=[min(pc(F[i]%(1<<t)),pc(F[i]>>(t+1))) for i in B]
        span=[min(t+1-(F[i]&-F[i]).bit_length(),F[i].bit_length()-1-t) for i in B]
        yield t,B,r,span
def test(n,rounds,seed=2012):
    rng=Random(n+seed)
    bound={}
    for r in range(rounds):
        s=rng.uniform(1.0/n,3.5/n)
        E=[(i,j,rng.randrange(2)) for i,j in combinations(range(n),2)
            if (r%2==0 and j-i in (1,n-1)) or rng.random()<s]
        F=profile(n,E)
        if F is None:continue
        for t,B,R,L in best(F):
            assert len(B)!=1 or max(R)==0
            if 2<=len(B)<=5:
                k=len(B)
                prev=bound.get(k,[0,0,0,0])
                a=[max(R),min(R),max(L),min(L)]
                if k==2 and (a[0]>prev[0] or a[1]>prev[1]):
                    print(n,t,B,R,L,E,F,flush=True)
                bound[k]=[max(x,y) for x,y in zip(a,prev)]
    print(n,bound,flush=True)
if __name__=="__main__":
    for n in range(7,18,2):
        test(n,12000 if n<15 else 2000)
