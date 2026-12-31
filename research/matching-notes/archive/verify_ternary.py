"""Finite checks of the ternary recursion and its exact fiber covers."""
from collections import Counter
from itertools import product
from random import Random

from ternary import solve, fiber, branches


def matchings(n, edges):
    def go(V, prefix):
        if not V:
            yield frozenset(prefix)
            return
        v = min(V)
        for i,(a,b,_) in enumerate(edges):
            if v in (a,b) and a in V and b in V:
                yield from go(V-{a,b},prefix+[i])
    return {x:sum(edges[i][2] for i in x)
            for x in go(set(range(n)),[])}


def check(n,E,stats,binary=True):
    ms = matchings(n,E)
    for t in range(3):
        f = {x for x,w in ms.items() if w%3==t}
        groups = branches(n,E,t)
        if groups is not None:
            assert len(groups)<=6
            actual = Counter(x for B in groups for x in ms if x<=set(B))
            assert actual==Counter(f), (t,E,groups,actual,f)
            stats["covered"] += 1
        else:
            stats["stuck"] += 1
    if binary:
        for t in range(n//2+1):
            ans = solve(n,E,t)
            stats[ans.status] += 1
            if ans.status=="YES":
                assert ms[frozenset(ans.witness)]==t
            elif ans.status=="NO":
                assert t not in ms.values()
            else:
                assert ans.status=="undecided"


def run():
    stats = Counter()
    for k in (1,2):
        for table in product((None,0,1),repeat=k*k):
            E = [(i//k,k+i%k,w) for i,w in enumerate(table) if w is not None]
            check(2*k,E,stats)
    rng = Random(417)
    for k in range(3,9):
        for _ in range(40):
            E = [(i,k+j,rng.randrange(2)) for i in range(k) for j in range(k)
                 if i==j or rng.randrange(5)==0]
            if rng.randrange(2):
                E.append((*rng.choice(E)[:2],rng.randrange(2)))
            check(2*k,E,stats)

    # Expand one left and one right vertex to a complete 3-by-2 and 2-by-3
    # group, respectively. Every port has parallel alternatives in the core.
    E = [(i,j,0) for i in range(3) for j in (3,4)]
    E += [(i,j,0) for i in (5,6) for j in (7,8,9)]
    for i,U in enumerate(((0,1,2),(10,),(11,))):
        for j,V in enumerate(((7,8,9),(12,),(13,))):
            E.extend((u,v,i*j) for u in U for v in V)
    check(14,E,stats,False)
    for t in (1,2):
        assert len(fiber(14,E,t))==3

    # Replace negative coefficients modulo 3 by paths with two red edges.
    G = []
    cap = 6
    for i,j in product(range(3),repeat=2):
        c = (i*j)%3
        if c==2:
            G.extend([(i,cap,1),(cap,cap+1,0),(cap+1,j+3,1)])
            cap += 2
        else:
            G.append((i,j+3,c))
    check(cap,G,stats)
    # No subgraph with a constant residue can contain two distinct
    # assignments of the independent unit switches.
    E = [(4*i+u,4*i+v,int(u==0 and v==2))
         for i in range(4) for u in (0,1) for v in (2,3)]
    assert branches(16,E,1) is None
    check(16,E,stats)
    dense = [(u,v+8,int(u==v and u%2==0)) for u in range(8) for v in range(8)]
    for t in range(3):
        assert branches(16,dense,t) is None
    print(stats)


if __name__=="__main__":
    run()
