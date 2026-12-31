"""Principal feasible sizes when all selected requests have individual directed paths."""
from itertools import combinations
from random import Random
from collections import Counter
rng=Random(80153)
def profile(edges,n,red):
    dp={0:1}
    for i in range(n):
        u={}
        for mask,s in dp.items():
            for j in edges[i]:
                if (1<<j)&mask: continue
                h=mask|1<<j
                u[h]=u.get(h,0)|s
            for a,(x,y) in enumerate(red):
                if x!=i or mask>>y&1: continue
                h=mask|1<<y
                u[h]=u.get(h,0)|(s<<(1<<a))
        dp=u
    return dp[(1<<n)-1]

def independent(edges,n,red):
    # Maximum rank path matrix. Sources/sinks may repeat. Bipartite matching
    # B rows are tails, columns heads. Select dummy arrows between all tails/heads.
    starts=set(j for i,j in red)
    sinks=set(i for i,j in red)
    dp={0:0}
    for i in range(n):
        out={}
        for S,a in dp.items():
            for j in edges[i]:
                if S>>j&1:continue
                T=S|1<<j
                out[T]=max(out.get(T,-1),a)
            if i in sinks:
                for j in starts:
                    if S>>j&1: continue
                    T=S|1<<j
                    out[T]=max(out.get(T,-1),a+1)
        dp=out
    return dp[(1<<n)-1]

def sample(n,rec=False):
    edges=[set([i]) for i in range(n)]
    q=rng.uniform(.12,.65)
    for i in range(n):
        for j in range(i):
            if rng.random()<q: edges[j].add(i)
            if rec and rng.random()<q: edges[i].add(j)
    reach=[set(N) for N in edges]
    for k in range(n):
        for i in range(n):
            if k in reach[i]: reach[i]|=reach[k]
    opts=[(i,j) for j,row in enumerate(reach) for i in row if i!=j]
    red=rng.sample(opts,min(rng.randint(3,8),len(opts)))
    if len(red)<3: return None
    val=profile(edges,n,red)
    levels={z.bit_count() for z in range(1<<len(red)) if val>>z&1}
    rank=independent(edges,n,red)
    return edges,red,levels,rank

if __name__=='__main__':
    for rec in [0,1]:
        C=Counter()
        for n in range(4,10):
            for _ in range(22000):
                ans=sample(n,rec)
                if ans is None:continue
                E,R,S,r=ans
                k=next(i for i in range(r+2) if i not in S)
                if k<max(S) and not C['gap']:
                    print('gap',rec,E,R,S,r,flush=True)
                    C['gap']+=1
                if k<=r and not C[k,r]:
                    print('deficit',rec,E,R,S,r,flush=True)
                C[k,r]+=1
        print(rec,C,flush=True)
