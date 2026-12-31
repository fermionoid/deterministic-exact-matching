"""Exhaustive matching comparison on signed factor-critical examples."""
from uniform_holes import *
from itertools import combinations
from paired_minors_search import Case
from random import Random

def test(seed=607,rounds=100):
    rng=Random(seed)
    total=0
    count=0
    seen=0
    for n in [1,3,5,7,9,11,13]:
        for i in range(rounds):
            edges=[]
            for u,v in combinations(range(n),2):
                if v==u+1 or v-u==n-1 or rng.random()<(0.37 if n<11 else .18):
                    edges.append((u,v,rng.randint(-8,7) if i%4 else 0,rng.randrange(2)))
                    if rng.random()<.12:
                        edges.append((u,v,rng.randint(-5,11),rng.randrange(2)))
            if i%7==2:edges=[(u,v,w<<135,p) for u,v,w,p in edges]
            rng.shuffle(edges)
            g=Case(n,[(u,v,w) for u,v,w,p in edges])
            lmask=sum(p<<j for j,(u,v,w,p) in enumerate(edges))
            values=[[(w,bin(x&lmask).count("1")%2)
                     for w,x in g.rec(g.full^(1<<s))] for s in range(n)]
            g.rec.cache_clear()
            h=[min(V)[0] for V in values]
            spread=min((max(min(w for w,l in V if l==b) for b in [0,1])-a
                        for a,V in zip(h,values) if len({l for w,l in V})>1),default=None)
            r=least_change(n,edges)
            assert (None if r is None else r[0])==spread,(n,edges,values,r)
            F=[(u,v,w+h[u]+h[v],p) for u,v,w,p in edges]
            for b in [0,1]:
                r=solve(n,F,b)
                want=min((w-a+sum(h) for a,V in zip(h,values) for w,l in V if l==b),default=None)
                assert (None if r is None else r[0])==want,(F,b,want,r)
                if r is not None:count+=1
            seen+=1
            total+=sum(map(len,values))
        print(n,seen,total,count,flush=True)
if __name__=="__main__":test()
