"""Independent exact checks for the fixed spectrum_monoid.py. No external packages."""
from heapq import heappush, heappop
from itertools import permutations
from math import gcd
from random import Random
from spectrum_monoid import bounds


def pm_spectrum(n, edges):
    rows = [[] for _ in range(n)]
    for i, j, c in edges:
        rows[i].append((1 << j, c))
    table = {0: {0}}
    for row in rows:
        new = {}
        for occupied, costs in table.items():
            for bit, price in row:
                if not occupied & bit:
                    new.setdefault(occupied | bit, set()).update(x+price for x in costs)
        table = new
    return table.get((1 << n)-1, set())


def minima(vals, modulus):
    """Least semigroup value per residue by shortest path on the residue group."""
    best = [None]*modulus
    best[0] = 0
    heap = [(0, 0)]
    while heap:
        v, i = heappop(heap)
        if best[i] != v:
            continue
        for a in vals:
            j = (i+a) % modulus
            if best[j] is None or best[j] > v+a:
                best[j] = v+a
                heappush(heap, (v+a, j))
    return best


def sides(vals):
    d = max(vals)
    return minima(vals, d), minima({d-a for a in vals}, d)


def outer(p, q, h):
    d = len(p)
    return {x for i in range(d) for x in range(p[i], h*d-q[-i]+1, d)}


def threshold_tests():
    totals = tight = checks = 0
    for d in range(1, 15):
        for mask in range(1 << (d-1)):
            vals = [0]+[i+1 for i in range(d-1) if mask >> i & 1]+[d]
            if gcd(*vals) != 1:
                continue
            totals += 1
            p, q = sides(vals)
            gaps = sorted((v-u for u, v in zip(vals, vals[1:])), reverse=True)
            threshold = max(1, sum(gaps[:2])-1)
            k = [(p[i]+q[-i])//d for i in range(d)]
            powers, old = {0}, {0}
            for h in range(1, 2*d+1):
                powers = {a+b for a in vals for b in powers}
                new = outer(p, q, h)
                assert powers <= new
                if h >= threshold or h >= 2*d-2 or len(vals) == 3:
                    assert powers == new
                if h == threshold-1 and powers != new:
                    tight += 1
                assert (old | {v+d for v in old} == new) == (max(k) < h)
                old = new
                checks += 1
    print('normalized tables', totals, 'table/count checks', checks, 'tight thresholds', tight)


def check_one(n, edges, counts):
    true = pm_spectrum(n, edges)
    cert = bounds(n, edges)
    if not true:
        assert cert is None
        return None
    low, high = min(true), max(true)
    g = gcd(*(a-low for a in true)) or 1
    d = (high-low)//g
    assert (low, g, d) == (cert.low, cert.step, cert.width)
    vals = {(a-low)//g for a in true}
    sample = set(cert.samples)
    assert {0, d} <= sample <= vals
    if d:
        p, q = sides(vals)
        assert sides(sample) == (p, q)
    for cost, pm in cert.samples.items():
        assert len(pm) == n and all(0 <= e < len(edges) for e in pm)
        assert [edges[e][0] for e in pm] == list(range(n))
        assert sorted(edges[e][1] for e in pm) == list(range(n))
        assert sum(edges[e][2] for e in pm) == low+g*cost
    powers = {0}
    for h in range(max(counts)+1):
        if h in counts:
            yes, maybe = cert.repeated(h)
            assert set(yes) <= powers <= maybe
            assert maybe == ({h*low+g*x for x in outer(p, q, h)} if d else {h*low})
            if h >= cert.guaranteed():
                assert set(yes) == maybe
            for total, reps in yes.items():
                assert len(reps) == h
                assert all(rep in cert.samples.values() for rep in reps)
                assert sum(edges[e][2] for rep in reps for e in rep) == total
        powers = {x+y for x in powers for y in true}
    return cert


def adversarial_graphs():
    rng = Random(131302)
    cases = [(0, []), (1, []), (1, [(0, 0, -17)]*4),
             (3, [(0, 0, 1), (0, 0, 6), (0, 1, -(1 << 3000)),
                  (1, 1, 2), (1, 2, 1 << 3000), (2, 2, -2), (2, 2, 8)])]
    for _ in range(350):
        n = rng.randrange(1, 8)
        prices = [rng.getrandbits(550) for _ in range(2*n)]
        scale = rng.choice([1, (1 << 350)-1, 1 << 750])
        edges = [(i, j, prices[i]-prices[n+j]+scale*rng.choice([-2, -1, 0, 0, 0, 3]))
                 for i in range(n) for j in range(n)
                 for _ in range(rng.choice([0, 0, 1, 1, 2, 3]))]
        rng.shuffle(edges)
        cases.append((n, edges))
    ok = sum(check_one(n, E, {0, 1, 2, 3}) is not None for n, E in cases)
    print('signed graphs', len(cases), 'with perfect matching', ok)


def small_H(weights):
    n = len(weights)
    return ([(i, i, 0) for i in range(n)]
            + [(i, i, c) for i, c in enumerate(weights)]
            + [(i, (i+1) % n, max(weights) if i == 0 else 0) for i in range(n)])


def network_tests():
    for m in range(2, 9):
        for r, M in ((2, 2*m+2), (m+1, m+2)):
            weights = [M]+[1]*r+[M]
            E = small_H(weights)
            info = check_one(len(weights), E, {m})
            A = pm_spectrum(len(weights), E)
            assert A == {j*M+k for j in range(3) for k in range(r+1)}
            D = 2*M+r
            assert set(info.samples) == {0, 1, D-1, D} | set(range(M, M+r+1))
            lower, upper = info.repeated(m)
            assert upper == set(range(m*D+1))
            assert m+1 not in lower and m+1 in upper
            if r == 2:
                assert 2*m+1 in upper and 2*m+1 not in lower
            else:
                assert A == set(range(D+1))
            if m == 2:
                print('weights', weights, 'A', sorted(A), 'B', sorted(info.samples),
                      'unknown', sorted(upper-set(lower)))
        E = [(0, 0, a) for a in (0, 1, m+2, m+3)]
        info = check_one(1, E, {m, m+1})
        assert info.guaranteed() == m+1
        assert m+1 in info.repeated(m)[1]-info.repeated(m)[0].keys()
    orderings = set(permutations([4, 1, 1, 1, 4]))
    for row in orderings:
        lo, up = bounds(5, small_H(row)).repeated(2)
        assert {3, 19} & (up-lo.keys())
    print('widths 2..8 and all', len(orderings), 'small weight orderings passed')


def incomplete_sampling():
    # Triangle 0,1,2 and leaf 3 at 2. Four parallel edges on 0,1.
    edges = [(0, 1, i) for i in range(4)]+[(0, 2, 0), (1, 2, 0), (2, 3, 0)]
    A = {a+b for u,v,a in edges for x,y,b in edges if len({u,v,x,y}) == 4}
    B = {0, 2, 3}
    assert A == {0, 1, 2, 3} and gcd(*A) == gcd(*B) == 1
    assert B == outer(*sides(B), 1) and B != A
    print('arbitrary sample', sorted(B), 'two tables agree but miss', sorted(A-B))


if __name__ == '__main__':
    incomplete_sampling()
    network_tests()
    adversarial_graphs()
    threshold_tests()
