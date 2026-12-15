"""Small brute-force checks of exterior_red, including the individual signs.

Run with python3 -B verify_exterior_red.py [--full].
"""
from collections import Counter
from itertools import combinations, product
from math import prod
from random import Random
from sys import argv

from exterior_red import find, _crossing, _signings, _red, _pfaffian


def matchings(n, edges):
    def visit(left):
        if not left:
            yield ()
            return
        first = min(left)
        for e, (u, v, bit) in enumerate(edges):
            if u != v and first in (u, v) and u in left and v in left:
                for suffix in visit(left-{u, v}):
                    yield (e,)+suffix
    return list(visit(set(range(n))))


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            p = x.bit_length()-1
            if p not in basis:
                basis[p] = x
                break
            x ^= basis[p]
    return len(basis)


def crossing(e, f):
    a, b = e
    c, d = f
    return len({a, b, c, d}) == 4 and ((a < c < b) != (a < d < b))


def check(n, edges, order, targets, stats, coefficients=False):
    sols = matchings(n, edges)
    pos = {v: i for i, v in enumerate(range(n) if order is None else order)}
    endpoints = {e: tuple(sorted((pos[u], pos[v])))
                 for e, (u, v, bit) in enumerate(edges) if u != v}
    blue = [e for e in endpoints if not edges[e][2]]
    red = [e for e in endpoints if edges[e][2]]
    adj = [sum(1 << j for j, f in enumerate(blue)
               if crossing(endpoints[e], endpoints[f])) for e in blue]
    diagonal, rows = _crossing([endpoints[e] for e in blue])
    assert len(rows) == rank(adj) == rank(rows)
    stats['max rank'] = max(stats['max rank'], len(rows))
    stats['graphs'] += 1
    for k in targets:
        answer = find(n, edges, k, order)
        truth = [M for M in sols if sum(edges[e][2] for e in M) == k]
        assert bool(truth) == (answer is not None), (n, edges, order, k, answer)
        if answer is not None:
            assert isinstance(answer, tuple)
            assert any(sorted(answer) == sorted(M) for M in truth)
            stats['witnesses'] += 1
        stats['targets'] += 1
        if not coefficients or n % 2 or k < 0 or k > n//2:
            continue
        # Direct Vandermonde formula, retaining only the crossing sign of
        # the selected blue edges and the tested blue signing.
        terms = []
        for M in truth:
            s = sorted(i for e in M if e in red for i in endpoints[e])
            weight = prod(j-i for i, j in combinations(s, 2))
            x = sum(1 << j for j, f in enumerate(blue) if f in M)
            q = sum(crossing(endpoints[e], endpoints[f])
                    for e, f in combinations(M, 2) if e in blue and f in blue)
            terms.append((x, (-1)**(k+q)*weight))
        masks = list(_signings(diagonal, rows))
        assert len(set(masks)) == 1 << len(rows)
        nonzero = False
        for j, mask in enumerate(masks):
            expected = sum(w * (-1)**bin(mask & x).count('1') for x, w in terms)
            entries = [(i, h, _red(i, h, k)) for e in red
                       for i, h in (endpoints[e],)]
            entries += [(*endpoints[e], {0: (-1)**((mask >> z) & 1)})
                        for z, e in enumerate(blue)]
            value = _pfaffian(n, entries).get((1 << (2*k))-1, 0)
            assert value == expected, (n, edges, order, k, mask, value, expected)
            if j == 0 and truth and not value:
                stats['first signing cancelled'] += 1
            nonzero |= bool(value)
            stats['signed coefficients'] += 1
        assert nonzero == bool(truth)


def main():
    rng = Random(570057)
    full = '--full' in argv
    stats = Counter()
    for n in (0, 2, 4):
        pairs = list(combinations(range(n), 2))
        for labels in product(range(4 if full else 3), repeat=len(pairs)):
            E = [(u, v, bit) for (u, v), t in zip(pairs, labels)
                 for bit in (0, 1) if t & (1 << bit)]
            check(n, E, None, range(n//2+1), stats, True)
    # An unsigned blue cancellation remains even with a forced red edge.
    E = [(0, 1, 0), (2, 3, 0), (0, 2, 0), (1, 3, 0), (4, 5, 1)]
    check(6, E, None, range(-1, 5), stats, True)
    for n in (1, 3, 5, 6, 8, 10):
        for t in range(60 if full else 8):
            order = list(range(n))
            rng.shuffle(order)
            E = [(u, v, rng.randrange(2)) for u, v in combinations(range(n), 2)
                 if rng.random() < .29]
            if n % 2 == 0:
                E += [(i+1, i, rng.randrange(2)) for i in range(0, n, 2)]
            if E:
                u, v, bit = rng.choice(E)
                E += [(v, u, bit), (u, v, 1-bit)]
            E += [(0, 0, 0), (0, 0, 1)]
            targets = range(n//2+1) if n <= 6 else range(3)
            check(n, E, order, targets, stats, n == 6 and t < 10)
    # Variable blue rank with exactly specified signed coefficients.
    for r in (2, 4, 6, 8):
        E = [(i, i+r, 0) for i in range(r)] + [(2*r, 2*r+1, 1)]
        check(2*r+2, E, None, [1], stats, True)
    assert stats['first signing cancelled']
    print(stats)


if __name__ == '__main__':
    main()
