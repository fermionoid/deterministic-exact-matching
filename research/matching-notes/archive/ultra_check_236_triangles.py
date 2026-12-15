"""Count perfect matchings of induced subgraphs by exact first-vertex recursion."""
from functools import lru_cache
from itertools import combinations
from collections import Counter

def graph(r):
    n=6*r+2
    E=[(0,1)]
    requests=[]
    for j in range(r):
        C=list(range(6*j+2,6*j+5))
        T=[x+3 for x in C]
        E.extend(combinations(C,2))
        for i,t in enumerate(T):
            E.extend([(0,t),(1,t),(C[i],t)])
            requests.append((C[i],T[(i+1)%3]))
    assert len(set(E))==len(E)==1+12*r
    nb=[0]*n
    for a,b in E:
        assert a<b
        nb[a]|=1<<b
        nb[b]|=1<<a
    allv=(1<<n)-1
    component=1
    while True:
        old=component
        for i in range(n):
            if (component>>i)&1:component|=nb[i]
        if old==component:break
    assert component==allv
    @lru_cache(None)
    def pm(remaining):
        if not remaining:return 1
        # Start with a low-degree vertex to keep this independent search small.
        v=remaining.bit_length()-1
        rest=remaining^(1<<v)
        adj=nb[v]&rest
        total=0
        while adj:
            total+=pm(rest^(adj&-adj))
            adj&=adj-1
        return total
    for i,j in combinations(range(n),2):
        assert pm(allv^(1<<i)^(1<<j))>0
    assert pm(allv)==1+6*r
    print("vertices, edges, two-deletions, PM",n,len(E),n*(n-1)//2,pm(allv))
    for extra in [0,1]:
        units=requests+([(0,1)] if extra else [])
        assert len(set(x for v in units for x in v))==2*len(units)
        counts=Counter()
        for s in range(1<<len(units)):
            removed=sum((1<<i)+(1<<j) for h,(i,j) in enumerate(units) if s>>h&1)
            num=pm(allv^removed)
            sizes=[((s>>(3*h))&7).bit_count() for h in range(r)]
            hub=(s>>(3*r))&1
            if 2 in sizes or sizes.count(1)+hub>1:expected=0
            elif hub:expected=1
            elif 1 in sizes:expected=2
            else:expected=1+6*sizes.count(0)
            assert num==expected
            if num:counts[s.bit_count()]+=1
        assert counts[0]==counts[len(units)]==1
        assert counts[1]==len(units)
        assert all(i%3!=2 for i in counts)
        print("m, feasible sets, by size",len(units),sum(counts.values()),sorted(counts.items()))
for r in range(1,6):graph(r)

