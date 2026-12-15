"""Exhaustive and seeded checks of both inclusions and individual witnesses."""
from itertools import product
from math import gcd
from random import Random
from spectrum_monoid import bounds


def all_costs(n, edges):
    by_row = [[] for _ in range(n)]
    for i,j,c in edges:
        by_row[i].append((j,c))
    def search(i, used, val):
        if i == n:
            yield val
        else:
            for j,c in by_row[i]:
                if not used & (1<<j):
                    yield from search(i+1, used|(1<<j), val+c)
    return set(search(0,0,0))


def irreducibles(values):
    # Test each possible generator independently, ignoring 0.
    present = {0}
    out = set()
    for v in sorted(values):
        if v in present:
            continue
        out.add(v)
        for b in range(v,max(values)+1):
            if b-v in present:
                present.add(b)
    return out


def instances():
    yield 0,[]
    for n in range(1,4):
        for words in product((-1,0,1),repeat=n*n):
            yield n,[(i//n,i%n,c) for i,c in enumerate(words) if c>=0]
    rnd = Random(102847)
    for _ in range(500):
        n = rnd.randrange(1,8)
        # Potentials can have far more bits than the normalized table.
        a = [rnd.randrange(-1<<130,1<<130) for _ in range(n)]
        b = [rnd.randrange(-1<<150,1<<150) for _ in range(n)]
        t = rnd.choice([1,1,1<<70,10**50+39])
        edges = [(i,j,a[i]+b[j]+t*rnd.randrange(-3,5))
                 for i in range(n) for j in range(n)
                 for _ in range(rnd.choice([0,0,1,1,1,2]))]
        yield n,edges


def check():
    tried = nonempty = repeated = exact = holes = missing = 0
    for n,edges in instances():
        tried += 1
        real = all_costs(n,edges)
        info = bounds(n,edges)
        if not real:
            assert info is None
            continue
        nonempty += 1
        lo,hi = min(real),max(real)
        g = gcd(*(x-lo for x in real)) or 1
        assert (lo,g,(hi-lo)//g) == (info.low,info.step,info.width)
        vals = {(x-lo)//g for x in real}
        seen = set(info.samples)
        missing += seen != vals
        assert seen <= vals
        for v,pm in info.samples.items():
            assert [edges[e][0] for e in pm] == list(range(n))
            assert sorted(edges[e][1] for e in pm) == list(range(n))
            assert sum(edges[e][2] for e in pm) == lo+v*g
        assert irreducibles(vals) <= seen
        assert irreducibles({info.width-y for y in vals}) <= {info.width-y for y in seen}
        limit = info.guaranteed()
        powers = {0}
        # Keep testing the older two-gap bound even when three elements are
        # now certified already at one copy.
        top = info.width-1 if len(seen)==3 else limit
        for m in range(1,top+2):
            powers = {u+v for u in powers for v in real}
            yes,maybe = info.repeated(m)
            assert set(yes) <= powers <= maybe
            if set(yes) == maybe:
                exact += 1
            if powers != maybe:
                holes += 1
            if m>=limit:
                assert set(yes) == maybe
            for c,pms in yes.items():
                assert len(pms)==m and sum(edges[e][2] for pm in pms for e in pm)==c
            repeated += 1
    print(dict(graphs=tried, feasible=nonempty, copies=repeated, certified=exact,
               strict_upper=holes, proxy_smaller=missing))


if __name__ == "__main__":
    check()
