"""Enumerate original near-perfect matchings without the jump transition."""
from jump_path import Jump,pop,bits
from collections import Counter
from functools import lru_cache
from random import Random

def verify(n,extra,rng,S):
    J=Jump(n,extra)
    adj=[[] for _ in range(2*n+1)]
    for i,(a,b,c) in enumerate(J.E):
        adj[a].append((b,c,i));adj[b].append((a,c,i))
    @lru_cache(None)
    def pm(U):
        if not U:return [(0,0,0)]
        a=next(bits(U))
        return [(t+c,d+int(i>=2*n),M|(1<<i)) for b,c,i in adj[a] if U>>b&1
                 for t,d,M in pm(U^(1<<a)^(1<<b))]
    allv=(1<<(2*n+1))-1
    solve=J.solver();K=rng.randrange(n+1);small=J.solver(K)
    S['graphs']+=1
    for h in range(2*n+1):
        cand=pm(allv^(1<<h))
        S['near']+=len(cand)
        for t in range(n+1):
            S['query']+=1
            Q=[(d,M) for w,d,M in cand if w==t]
            ans=solve(h,t,0)
            a=small(h,t,0)
            if not Q:
                assert a is None and ans is None;continue
            if a:assert (a[0],a[2]) in Q
            S['YES']+=1
            lo=min(d for d,M in Q)
            C=[M for d,M in Q if d==lo]
            assert ans and (ans[0],ans[1])==(lo,len(C)) and ans[2] in C
            S['minimum']+=len(C)
            S['restricted_miss']+=not a
            S['same_best']+=bool(a and a[0]==lo)
            S['max_chords']=max(S['max_chords'],lo)
            if lo:
                state=(h,t,0)
                for i in ans[3]:
                    j,w,p=state
                    state=next(q for q,e,_,_ in J.steps(j,w,p,J.direction(j,w,p)) if e==i)
                    x,y,p=state
                    if x==2*y and J.direction(x,y,p):S['detour']+=1
                assert not J.direction(*state)
    S['states']+=solve.cache_info().currsize
    solve.cache_clear();small.cache_clear();pm.cache_clear()
if __name__=="__main__":
    rng=Random(352683);S=Counter()
    for i in range(900):
        n=rng.randrange(1,8)
        extra=[]
        for j in range(rng.randrange(0,2*n+9)):
            a,b=rng.sample(range(2*n+1),2)
            extra.append((a,b,rng.randrange(2)))
        verify(n,extra,rng,S)
    print(S)
