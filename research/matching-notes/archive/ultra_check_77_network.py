"""Temporal DAG search with exact disjoint-path reachability over all occupancy masks."""
from itertools import permutations,combinations
from collections import Counter

def rotate(pi,x):
    return sum(1<<j for i,j in enumerate(pi) if x>>i&1)

def search(pi,cap):
    n=len(pi)
    masks=range(1<<n)
    to=[rotate(pi,x) for x in masks]
    triples=[(x,to[x]) for x in masks if x.bit_count()==3]
    shifts=[(a,b,[(u,(1<<b)^(1<<a)^u) for u in masks if u>>a&1 and not u>>b&1])
            for a,b in permutations(range(n),2)]
    initial=tuple(1<<i for i in masks)
    seen={initial}
    now={initial:()}
    hist=Counter()
    typ=Counter()
    witness=None
    while now:
        new={}
        for state,E in now.items():
            def can(x,y): return (state[to[y]]>>x)&1
            if all(can(1<<i,1<<i) for i in range(n)):
                hist['all singles']+=1
                if witness is None:
                    witness=E
                assert all(not can(x,x) for x,y in triples)
                for i,j in combinations(range(n),2):
                    x=(1<<i)|(1<<j)
                    if can(x,x):continue
                    for v,w in permutations([a for a in range(n) if a not in (i,j)],2):
                        t=(1<<v)|(1<<w)
                        if not can(t,t) or not can(x|t,x|t):continue
                        hist['bad U, good T, full four']+=1
                        if can((1<<v)|(1<<i),x) or can(x,(1<<w)|(1<<i)):continue
                        assert can((1<<v)|(1<<i),(1<<w)|(1<<i))  # e != bd
                        typ[can(1<<v,1<<i),can(1<<i,1<<w),can(1<<v,1<<w),can(1<<w,1<<v)]+=1
                        hist['C with unequal x']+=1
            for a,b,z in shifts:
                d=list(state)
                for u,v in z:
                    d[v]|=d[u]
                N=tuple(d)
                if N in seen or any(N[y]>>x&1 for x,y in triples):
                    continue
                seen.add(N)
                new[N]=E+((a,b),)
                if len(seen)>=cap:
                    print(pi,'truncated',len(seen),dict(hist),witness,flush=True)
                    return
        now=new
    print(pi,'closed',len(seen),dict(hist),'C patterns',dict(typ),'first',witness,flush=True)

if __name__=='__main__':
    for pi in ((1,2,3,0),(1,0,3,2),(1,2,3,4,0),(1,2,3,0,4)):
        search(pi,120000)
    for pi in ((1,2,3,4,5,0),(1,2,3,4,0,5),(1,2,3,0,4,5),(1,2,3,0,5,4),(1,0,3,2,5,4)):
        search(pi,50000)
