"""Exhaustive small checks for Section 43. No flow library is needed.

Use subset expansion of all endpoints of disjoint paths as the oracle.
Enumerate all vertex colorings, rather than the Toeplitz subfamily.
"""
from itertools import combinations, permutations, product
from collections import Counter
from random import Random


def oracle(n,d,arcs):
    # At most one source per path. If paths end at d points, no
    # path uses another source internally. For a partial independent
    # set, shorten paths to their last source and add unused sources.
    initial = tuple((i,) for i in range(d))
    todo = [initial]
    seen = {initial}
    bases = set()
    for paths in todo:
        used = set().union(*paths)
        bases.add(frozenset(p[-1] for p in paths))
        for i,p in enumerate(paths):
            for v in set(arcs[p[-1]])-used:
                y = paths[:i]+(p+(v,),)+paths[i+1:]
                if y not in seen:
                    todo.append(y)
                    seen.add(y)
    return bases


def verify(n,d,arcs,stats):
    bases = oracle(n,d,arcs)
    V = frozenset(range(n))
    if set().union(*bases)!=V:
        return
    stats['networks'] += 1
    pred = [frozenset(i for i in V if j in arcs[i]) for j in V]

    def closure(S):
        rank = max(len(B&S) for B in bases)
        candidates = set().union(*(B for B in bases if len(B&S)==rank))
        return S|(V-candidates),rank

    def chains(G):
        F,r = closure(G)
        if r==d:
            return {frozenset()}
        boundary = {v for v in F if v<d or pred[v]-F}
        assert len(boundary)==r
        options = set()
        for v in boundary:
            if v<d:
                options.add(frozenset([v]))
            else:
                for S in chains(F|pred[v]):
                    options.add(S|{v})
        return options

    require = [{T|{v} for T in chains(frozenset([v]))} for v in V]
    allowed = Counter()
    for colors in product(range(d),repeat=n):
        parts = [set() for j in range(d)]
        for v in V:
            if any(all(colors[x]==colors[v] for x in S) for S in require[v]):
                parts[colors[v]].add(v)
        for t in product(*parts):
            assert frozenset(t) in bases
            allowed[t] += 1
        stats['colorings'] += 1
    for B in bases:
        for t in permutations(B):
            assert allowed[t]>=d**max(n-d*d,0)
            stats['ordered bases'] += 1


def main():
    stats = Counter()
    for n,d in ((4,2),(5,3),(5,2)):
        edges = [(i,j) for i in range(n) for j in range(d,n) if i!=j]
        for mask in range(1<<len(edges)):
            adj = [set() for _ in range(n)]
            for a,(i,j) in enumerate(edges):
                if (mask>>a)&1:
                    adj[i].add(j)
            verify(n,d,adj,stats)
    rng = Random(43043)
    for n,d in ((6,3),(7,3),(6,4)):
        for _ in range(45):
            adj = [{j for j in range(n) if j!=i and rng.random()<0.4}
                   for i in range(n)]
            verify(n,d,adj,stats)
    print(stats)


if __name__=='__main__':
    main()
