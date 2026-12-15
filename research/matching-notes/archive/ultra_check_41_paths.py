"""Explore whether a single change of pairing takes a path outside the class
partitionable into paths. All endpoints alternate in the given circular order."""
from itertools import combinations
from functools import lru_cache
from ultra_check_41_three import all_pairings
from ultra_check_41_switch import tree, crosses

def path(P):
    G=tree(P)
    return G is not None and max(map(len,G))<=2

def alter(P):
    S=sorted(v for e in P for v in e)
    return all((u-v)%2 for u,v in zip(S,S[1:]+S[:1]))

@lru_cache(None)
def good(P):
    if not P: return True
    if len(P)==1:return alter(P)
    if alter(P) and path(P):return True
    G=tree(P)
    if alter(P) and G is not None: return False
    for k in range(1,len(P)):
        for part in combinations(P[1:],k-1):
            Q=(P[0],)+part
            if alter(Q) and path(Q) and good(tuple(e for e in P if e not in Q)):
                return True
    return False

def genpaths(n):
    if n==1:
        yield ((0,1),)
        return
    # with a designated leaf as the last entry. Extend the stored path by one
    # chord meeting that leaf only, bracketing one of its endpoints.
    for P in genpaths(n-1):
        for x in P[-1]:
            def f(u):return u if u<x else u+1 if u==x else u+2
            yield tuple((f(u),f(v)) for u,v in P)+((x,x+2),)

def check_proposed_partition(T,i,j,P):
    groups=[[e] for e in P]
    for block in [T[:i],T[j+1:]]:
        if not block: continue
        hit=[k for k,e in enumerate(P) if any(crosses(e,f) for f in block)]
        assert len(hit)==1
        groups[hit[0]].extend(block)
    groups.extend([[e] for e in T[i+1:j]])
    assert sum(map(len,groups))==len(T)
    assert all(alter(g) and path(g) for g in groups)

def trial(n):
    cnt=0
    for T in genpaths(n):
        assert path(T)
        for i,j in combinations(range(n),2):
            for P in all_pairings(set(T[i]+T[j])):
                if T[i] in P:continue
                L=tuple(sorted([t for k,t in enumerate(T) if k!=i and k!=j]+list(P)))
                cnt+=1
                check_proposed_partition(T,i,j,P)
                if n<=7 and not good(L):
                    print('failed',n,T,i,j,P,L)
                    return False
        good.cache_clear()
    print('all',n,cnt,flush=True)
    return True
if __name__=='__main__':
    for n in range(2,11):
        if not trial(n):break
