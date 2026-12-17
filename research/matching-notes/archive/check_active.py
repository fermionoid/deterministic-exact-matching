"""Tiny independent expansion as reference for the dynamic programme."""
from random import Random
from itertools import combinations
from collections import Counter
from functools import lru_cache
from active_unions import UnionDP,bits,size

def test(n,E,F,rng,stats,network=False):
    v=2*n+1;allv=(1<<v)-1
    A=[[] for _ in range(v)]
    for i,(u,w,c) in enumerate(E):
        A[u].append((w,i));A[w].append((u,i))
    @lru_cache(None)
    def pm(s):
        if not s:return ((),)
        a=(s&-s).bit_length()-1
        return tuple((i,)+M for b,i in A[a] if s>>b&1 for M in pm(s^(1<<a)^(1<<b)))
    U=UnionDP(v,E,F,None if network else lambda s:bool(pm(s)))
    stats['graphs']+=1
    width={};wmax=[0]*v
    for h in range(v):
        for M in pm(allv^(1<<h)):
            stats['near_PM']+=1
            t=sum(E[i][2] for i in M)
            outside=[i for i in M if i not in F]
            for i in outside:
                assert not (U.K[i]>>h&1)
                for j in M:
                    assert (U.ends[j]&U.K[i]) in (U.ends[j],0)
            for i,j in combinations(outside,2):
                a,b=U.K[i],U.K[j]
                assert a!=b
                assert bool(U.ends[i]&b)==(not a&~b)
                assert bool(U.ends[j]&a)==(not b&~a)
                if not a&~b or not b&~a:stats['nested_pairs']+=1
                elif a&b:
                    if not stats['overlap_pairs']:
                        print("overlap",n,E,F,h,M,i,j,a,b,flush=True)
                    stats['overlap_pairs']+=1
            w=max(k for k in range(len(outside)+1) for C in combinations(outside,k)
                  if all(U.K[i]&~U.K[j] and U.K[j]&~U.K[i] for i,j in combinations(C,2)))
            width[h,t]=min(width.get((h,t),n+1),w)
            wmax[h]=max(wmax[h],w)
    for k in sorted({rng.randrange(n+1),max(wmax)}):
        assert U.fits(k)==(max(wmax)<=k)
        for h in range(v):
            assert U.fits(k,h)==(wmax[h]<=k)
        out=U.truncated(k)
        assert {x for x,w in width.items() if w<=k}<=set(out)<=set(width)
        for (h,t),M in out.items():
            assert sorted([h]+[x for i in M for x in E[i][:2]])==list(range(v))
            assert sum(E[i][2] for i in M)==t
        stats['verified']+=len(out)
        stats['tables']+=1
        stats['complete']+=set(out)==set(width)
        stats['certified']+=max(wmax)<=k
    stats['improved']+=max(wmax)<max((sum(i not in F for i in M) for h in range(v) for M in pm(allv^(1<<h))),default=0)
    pm.cache_clear()

if __name__=="__main__":
    rng=Random(52991);stats=Counter()
    for i in range(1300):
        n=rng.randrange(2,6);v=2*n+1
        E=[(j,j+1,rng.randrange(2)) for j in range(2*n)]
        F=set(j for j in range(2*n) if rng.randrange(4))
        for _ in range(rng.randrange(0,2*n+5)):
            u,w=rng.sample(range(v),2)
            E.append((u,w,rng.randrange(2)))
        test(n,E,F,rng,stats,i%25==0)
    print(stats)
