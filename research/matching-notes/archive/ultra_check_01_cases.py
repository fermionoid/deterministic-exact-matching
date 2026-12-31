"""Independent finite checks for ultra_review_01.md. Python 3.9+, stdlib only."""
from fractions import Fraction
from itertools import permutations, product
from math import prod


def neighbours(step, subset):
    result = 0
    for i, row in enumerate(step):
        if subset >> i & 1:
            result |= row
    return result


def transitions(step):
    """Possible exit masks for each active input, via injective assignments."""
    out = []
    for active in range(1 << len(step)):
        masks = {0}
        for i, row in enumerate(step):
            if active >> i & 1:
                masks = {used | (1 << j) for used in masks for j in range(len(step))
                         if row >> j & 1 and not (used >> j & 1)}
        out.append(frozenset(masks))
    return out


def exhaustive_ports(family, length):
    """States are SETS of reachable masks for ONE word. Distinct states stay separate."""
    tables = [transitions(step) for step in family]
    for start in range(len(tables[0])):
        states = {frozenset([start])}
        for _ in range(length):
            states = {frozenset.union(*(table[mask] for mask in state))
                      for state in states for table in tables}
        assert all(start in state for state in states)
    print('m=3, steps=%d, matrices=%d, words=%d, all port sets return' %
          (length, len(family), len(family)**length))


def ports():
    dense = [s for s in product([3, 5, 6, 7], repeat=3)
             if all(sum(row >> j & 1 for row in s) >= 2 for j in range(3))]
    sparse = list(permutations([3, 5, 6]))
    exhaustive_ports(dense, 7)
    exhaustive_ports(sparse, 5)
    # Parallel multiplicities do not affect reachability. Six identity steps.
    for perm in [(1, 0), (1, 0, 2)]:
        m = len(perm)
        steps = [tuple(1 << j for j in range(m))]*6 + [tuple(1 << j for j in perm)]
        active = [{s} for s in range(1 << m)]
        for step in steps:
            trans = transitions(step)
            active = [set().union(*(trans[t] for t in states)) for states in active]
        good = [s for s in range(1 << m) if s in active[s]]
        assert good == ([0, 3] if m == 2 else [0, 3, 4, 7])
        print('parallel degree', m, 'return masks', good)
    # Simple graph, missed dense threshold by 1. A=0..6. Delete index 7 at each inner layer.
    full, a = (1 << 15)-1, (1 << 7)-1
    r = a
    for nxt in [a | (1 << 7)]*6 + [full ^ a]:
        step = [nxt]*7 + [full]*8
        assert min(bin(x).count('1') for x in step) == 8
        assert min(sum(row >> j & 1 for row in step) for j in range(15)) == 8
        r = neighbours(step, r)
        if nxt != full ^ a:
            r &= ~(1 << 7)
    assert not r & a
    print('dense near miss, cut=6 < t=7')
    # Simple graph, missed sparse threshold by 1. D*=3, L=4.
    r = 1
    for nxt in [3, 7, 15, 31, 126]:
        step = [nxt if r >> i & 1 else 127 for i in range(7)]
        assert min(bin(neighbours(step, s)).count('1') - bin(s).count('1')
                   for s in range(1, 127)) == 1
        r = neighbours(step, r)
    assert not r & 1
    print('sparse near miss, last reachable mask', r)


def determinant(rows):
    a = [[Fraction(x) for x in row] for row in rows]
    sign, n = 1, len(a)
    for j in range(n):
        pivot = next(i for i in range(j, n) if a[i][j])
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign *= -1
        for i in range(j+1, n):
            c = a[i][j] / a[j][j]
            a[i] = [u-c*v for u, v in zip(a[i], a[j])]
    return sign * prod(a[j][j] for j in range(n))


def integrality():
    # A rectangle ijkl means +(i,k)+(j,l)-(i,l)-(j,k), with i<j, k<l.
    rects = ('2423 1214 0124 0101 2401 0202 1213 2303 '
             '3404 3402 0323 3414 0413 1403 1224 0304').split()
    w = ((0, 1, 2, 1, 0), (-1, 0, 2, -1, 0), (0, 0, 2, -1, 0),
         (0, 0, 0, -1, 0), (0, 0, 0, 0, 0))
    rows = []
    for code in rects:
        i, j, k, l = map(int, code)
        rows.append([(int(u == i)-int(u == j))*(int(v == k)-int(v == l))
                     for u, v in product(range(4), repeat=2)])
    det = determinant(rows)
    assert abs(det) == 3
    # Replace each edge by a private 5-edge path. When active it uses slots 0,2,4.
    edges, red = [], set()
    for i, j in product(range(5), repeat=2):
        z = 10 + 4*(5*i+j)
        path = [i, z, z+1, z+2, z+3, 5+j]
        red.update(len(edges) + 2*t for t in range(w[i][j]+1))
        edges.extend(zip(path, path[1:]))
    matchings = {}
    for p in permutations(range(5)):
        M = {5*(5*i+j)+slot for i, j in product(range(5), repeat=2)
             for slot in ([0, 2, 4] if p[i] == j else [1, 3])}
        assert len(M) == 55 and len({v for e in M for v in edges[e]}) == 110
        assert len(M & red) == 5 + sum(w[i][p[i]] for i in range(5))
        matchings[p] = M
    # Fix outside paths first in each scan. Only the two specified completions remain.
    obs = []
    for code in rects:
        i, j, k, l = map(int, code)
        p = next(p for p in matchings if p[i] == k and p[j] == l)
        other = list(p)
        other[i], other[j] = l, k
        X, Y = matchings[tuple(other)], matchings[p]
        common = X & Y
        assert sum(common <= M for M in matchings.values()) == 2
        obs.append(len(Y & red)-len(X & red))
    assert obs == [3] + [0]*15
    values = sorted({len(M & red) for M in matchings.values()})
    q = {Fraction(2*(x-values[0]), 3) for x in values}
    assert any(x.denominator == 3 for x in q)
    print('K5,5 paths, det=%s, observed=%s, costs=%s' % (det, obs, values))
    for v in values[:2]:
        print('cost', v, 'permutation', next(p for p,M in matchings.items() if len(M & red) == v),
              'Q', Fraction(2*(v-values[0]), 3))
    assert Fraction(55*2, 3) < 128+1


def altered_obstruction():
    """Small numerical example for the cost/flow failure, not the flatness bound."""
    a = (1, 15, 32)
    m, layers = 6, 128
    n_side = m*(1 + len(a)*layers)
    target = n_side//2
    T = 72
    quota = target-2*T
    for x in product(range(m+1), repeat=len(a)):
        if sum(x) <= m:
            assert (2*x[0]-1 + 15*(2*x[1]-1)) % 32
            for z in [0, 1]:
                assert quota+2*sum(v*t for v, t in zip(a, x))-z != target
    # Use a single number for each layer. Number 0 is the common layer.
    def vertex(layer, j):
        return m*layer + j

    initial = {0: list(range(m))}
    prices = {}  # (left, right) -> red indicator
    last = (len(a)-1)*layers+1
    chord = vertex(last, 0), vertex(last+1, 2)
    for i, weight in enumerate(a):
        first = i*layers+1
        for t in range(1, layers+1):
            layer = first+t-1
            initial[layer] = list(range(m))
        for t in range(layers+1):
            u = first+t-1 if t else 0
            v = first+t if t < layers else 0
            for j in range(m):
                x = vertex(u, j)
                marked = 1 <= t <= 2*weight
                if (x, x) not in prices:
                    prices[x, x] = int(not marked and quota > 0)
                    quota -= prices[x, x]
                for k in (j, (j+1) % m):
                    prices[x, vertex(v, k)] = int(marked or prices[x, x])
    assert quota == 0 and chord not in prices
    prices[chord] = 0
    base = set()
    for layer in initial:
        for j in initial[layer]:
            u = vertex(layer, j)
            if 0 < layer < last:
                v = u
            else:
                dest = last if not layer else layer+1 if layer < last+layers-1 else 0
                v = vertex(dest, (j+1) % m)
            base.add((u, v))
    four = {(vertex(last, j), vertex(last+1, k)) for j in (0, 1) for k in (1, 2)}
    other = base ^ four
    for M in (base, other):
        assert len(M) == n_side and M <= prices.keys()
        assert {u for u,v in M} == {v for u,v in M} == set(range(n_side))
    cost = [sum(prices[e] for e in M) for M in (base, other)]
    assert cost == [1395, 1394]
    print('altered graph, vertices', 2*n_side, 'edges', len(prices),
          'half target', target, 'full last-chain costs', cost)


if __name__ == '__main__':
    ports()
    integrality()
    altered_obstruction()
