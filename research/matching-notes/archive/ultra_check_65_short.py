"""Simple-path-only gap. Exact enumeration with weights scaled to integers."""
from collections import Counter
from itertools import product, permutations
from random import Random

counts = Counter()


def paths(n,edges):
    def walk(path):
        yield path
        for y in range(n):
            if y not in path and (path[-1],y) in edges:
                yield from walk(path+(y,))
    return list(walk((0,)))


def verify(n, arcs, B, unit, rng):
    def length(P):
        return sum(arcs[e] for e in zip(P,P[1:]))
    pref=paths(n,arcs)
    full=[p for p in pref if p[-1]==n-1]
    if any(B-unit < length(p)<B for p in full):
        return
    fam=[p for p in full if length(p)<=B-unit]
    if not fam or min(map(len,fam))<=2:
        return
    x=[0]+[rng.randrange(0,10) for _ in range(n-2)]+[0]
    def cost(P):
        return sum(x[i] for i in P[:-1])
    den=min(map(cost,fam))
    if not den:
        x=[0]+[w+1 for w in x[1:-1]]+[0]
        den=min(map(cost,fam))
    counts['graphs']+=1
    counts['short']+=len(fam)
    counts['also_long']+=len(fam)<len(full)
    # A brute oracle for d(Q) using the full set of simple short paths.
    def d(Q):
        return min([den]+[cost(P[:j+1]) for P in fam for j in range(len(P))
                          if len(P)-j<=len(Q) and P[j:]==Q[j-len(P):]])
    jump={}
    hit=[set() for i in range(den)]
    for P in fam:
        for j in range(len(P)-1):
            Q=P[j:]
            v=Q[0]
            low,hi=d(Q),d(Q[1:])
            assert low<=hi<=low+x[v]
            if hi>low:
                key=(v,length(Q)//unit)
                assert jump.setdefault(key,low)==low
                for i in range(low,hi):
                    hit[i].add(v)
    assert all(all(set(P[1:-1]) & H for P in fam) for H in hit)
    assert sum(map(len,hit)) <= (B//unit)*sum(x)
    # Measure failures of substituting walks for simple paths.
    for P,Q in permutations(fam,2):
        for v in set(P[1:-1])&set(Q[1:-1]):
            if abs(length(P[P.index(v):])-length(Q[Q.index(v):]))>=unit:
                continue
            R=P[:P.index(v)]+Q[Q.index(v):]
            if B-unit<length(R)<B:
                assert len(R)>len(set(R))
                counts['forbidden_walk']+=1


def main():
    rng=Random(6502)
    verify(4,{(0,1):0,(1,2):1,(2,3):1,(0,2):0,(2,1):1,(1,3):3},8,4,rng)
    # Every directed 4-vertex topology without arcs into source, out of
    # sink or direct source-sink. Arc costs in quarters.
    slots=[(0,1),(0,2),(1,2),(2,1),(1,3),(2,3)]
    for a in product((None,0,1,3,5,8),repeat=len(slots)):
        verify(4,{e:w for e,w in zip(slots,a) if w is not None},8,4,rng)
    for i in range(2400):
        n=rng.choice([5,6,7,8])
        edges={(u,v):rng.choice([0,0,1,2,3,4,9,15])
               for u in range(n-1) for v in range(1,n)
               if u!=v and (u,v)!=(0,n-1) and rng.randrange(10)<4}
        verify(n,edges,rng.randint(5,14),4,rng)
    for B in range(2,7):
        n=2*B
        if B<=3:
            verify(n+2,{(i,j):j-i-1 for i in range(n+1)
                        for j in range(i+1,n+2)}, B,1,rng)
        size=[mask for mask in range(1<<n) if n-mask.bit_count()<=B-1]
        # The largest set of surviving vertices avoiding all short paths.
        mx=max(s.bit_count() for s in range(1<<n) if s.bit_count()<n-B+1)
        assert n-mx==B and min(z.bit_count() for z in size)==n-B+1
    assert counts["forbidden_walk"]>0
    print(dict(counts))


if __name__=="__main__":
    main()
