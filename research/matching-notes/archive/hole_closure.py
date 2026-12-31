"""Boolean support propagation for matching costs after a bounded deletion.

All empirical searches use an exponential oracle for exact min/max at each
hole set. This is a diagnostic, not a decision algorithm on unknown spectra.
"""
from itertools import combinations
from functools import lru_cache
from random import Random


class Closure:
    def __init__(self,n,E,depth=2):
        self.n=n
        self.E=list(E)
        full=(1<<n)-1
        adj=[[] for i in range(n)]
        for i,j,c in self.E:
            adj[i].append((j,c));adj[j].append((i,c))
        @lru_cache(None)
        def truth(U):
            if U==full:return 1
            y=full^U
            i=(y&-y).bit_length()-1
            ans=0
            for j,c in adj[i]:
                if not U>>j&1:
                    ans|=truth(U|(1<<i)|(1<<j))<<c
            return ans
        self.truth=truth
        self.upper={}
        self.required={}
        self.h={}; self.layers=[]
        self.moves={}
        for d in range(min(depth,n//2)+1):
            self.layers.append([])
            for W in combinations(range(n),2*d):
                U=sum(1<<j for j in W)
                S=truth(U)
                if not S:continue
                self.layers[-1].append(U)
                self.upper[U]=(1<<S.bit_length())-(S&-S)
                self.required[U]=(1<<(S.bit_length()-1))|(S&-S)
                if d<depth and 2*d<n:
                    self.moves[U]=[[(U|(1<<i)|(1<<j),w) for j,w in adj[i] if not U>>j&1]
                                   for i in range(n) if not U>>i&1]
        self.up=self.close(self.upper.copy())

    def close(self,live):
        while True:
            edited=False
            for layer in self.layers[:-1]:
                for U in layer:
                    a=live[U]
                    for group in self.moves[U]:
                        b=0
                        for v,w in group:
                            f=live.get(v,0)
                            if not f:continue
                            if f&~(a>>w):
                                f&=a>>w
                                if self.required[v]&~f:return None
                                live[v]=f;edited=True
                            b|=f<<w
                        a&=b
                        if self.required[U]&~a:return None
                    if a!=live[U]:
                        live[U]=a;edited=True
            if not edited:return live

    def undecided(self):
        live=self.up.get(0,0)
        truth=self.truth(0)
        res=[]
        for t in range(live.bit_length()):
            if not live>>t&1 or self.required[0]>>t&1:continue
            if not truth>>t&1:
                res.append((t,'no'))
                continue
            candidate=self.up.copy()
            candidate[0]^=1<<t
            if self.close(candidate) is not None:res.append((t,'yes'))
        return res

def sample(n,k,c=2,dens=.45,seed=432):
    rng=Random(seed+n)
    stats={}
    for _ in range(k):
        E=[(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
           if v==u+1 or v-u==n-1 or rng.random()<dens]
        h=Closure(n,E,c)
        for t,tag in h.undecided():
            if tag not in stats:
                stats[tag]=[0,E,t,h.truth(0)]
            stats[tag][0]+=1
        h.truth.cache_clear()
    print(n,dens,{tag:(count,t,bin(z)) for tag,(count,E,t,z) in stats.items()},flush=True)
    return stats

if __name__=='__main__':
    for d in [.12,.45,.75]:
        for n in [8,10,12,14,16]:
            sample(n,20,dens=d)
