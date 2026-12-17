"""Exact certificates for five homogeneous cycles with two contacts per pair.
Run this file without options to verify using the Python 3 standard library.
The optional --build mode uses highspy but checks all output exactly.
"""
from itertools import combinations, permutations, product
from pathlib import Path
import json

def shapes():
    # + runs on circle i concern j > i, - runs concern j < i.
    # Sorted first + run, first contact with a higher partner numbered 1.
    for plus in [[(1, 2)], [(1,), (2,)]]:
        for minus in [[(-1, -2)], [(-2, -1)], [(-1,), (-2,)]]:
            for tail in permutations(plus[1:] + minus):
                runs = (plus[0],) + tail
                for reverse in product(range(2), repeat=len(tail)):
                    for flip in product(range(2), repeat=2):
                        yield runs, (0,) + reverse, flip


def links(n, shape, color):
    runs, reverse, flip = shape
    pairs = list(combinations(range(n), 2))
    edges = []
    for i in range(n):
        row = []
        for group, backwards in zip(runs, reverse):
            low = group[0] < 0
            partners = range(i) if low else range(i + 1, n)
            for j in sorted(partners, reverse=backwards):
                b = 4 * pairs.index(tuple(sorted((i, j))))
                for move in group:
                    h = abs(move) - 1
                    incoming = b + 2*h + (flip[h] if low else 0)
                    bit = ((color >> h) & 1) if low else 0
                    row.append((incoming, bit))
        assert len(row) == 2*n - 2
        for k, (u, p) in enumerate(row):
            v, q = row[(k+1) % len(row)]
            edges.append((u ^ 1, v, p ^ q ^ int(k+1 == len(row))))
    return edges


def verify(shape, color, cert):
    n, sums = cert
    assert n in (4, 5)
    E = links(n, shape, color)
    counts = [0] * len(E)
    for mask, m in sums:
        assert type(m) is int and m > 0 and 0 < mask < 1 << len(E)
        used = set()
        parity = 0
        for h, (x, y, p) in enumerate(E):
            if (mask >> h) & 1:
                assert x != y and x not in used and y not in used
                used.update([x, y])
                parity ^= p
                counts[h] += m
        assert parity == 0 and all(x ^ 1 in used for x in used)
    a = 2*n - 2
    assert any(counts)
    for k in range(0, len(E), a):
        assert len(set(counts[k:k+a])) == 1


def build(shape, color):
    # LP is used only to discover a nonnegative sum.
    from fractions import Fraction
    from math import lcm
    import highspy as hs
    for n in [4, 5]:
        E = links(n, shape, color)
        adj = [[(i ^ 1, 0, 0)] for i in range(len(E))]
        for h, (u, v, p) in enumerate(E):
            adj[u].append((v, 1 << h, p))
            adj[v].append((u, 1 << h, p))

        def extend(S, mask=0, parity=0):
            if not S:
                if mask and not parity:
                    yield mask
                return
            i = (S & -S).bit_length() - 1
            for j, m, p in adj[i]:
                if (S >> j) & 1:
                    yield from extend(S ^ (1 << i) ^ (1 << j), mask | m, parity ^ p)

        h = hs.Highs()
        h.setOptionValue('output_flag', False)
        h.setOptionValue('threads', 1)
        for _ in E:
            h.addRow(0, 0, 0, [], [])
        h.addRow(1, 1, 0, [], [])
        a = 2*n - 2
        for i in range(n):
            h.addCol(0, 0, 1, a+1, list(range(i*a, i*a+a)) + [len(E)], [-1]*a+[1])
        masks = list(extend((1 << len(E)) - 1))
        for mask in masks:
            support = [k for k in range(len(E)) if (mask >> k) & 1]
            h.addCol(1, 0, 1, len(support), support, [1]*len(support))
        h.run()
        if h.getModelStatus() == hs.HighsModelStatus.kOptimal:
            xs = [Fraction(x).limit_denominator(10**6) for x in h.getSolution().col_value[n:]]
            den = lcm(*(x.denominator for x in xs))
            cert = n, [(m, int(x*den)) for m, x in zip(masks, xs) if x]
            verify(shape, color, cert)
            return cert
    raise ValueError((shape, color))


def main(rebuild=False):
    assert __debug__
    file = Path(__file__).with_suffix('.json')
    cases = [(s, p) for s in shapes() for p in range(4)]
    assert len(cases) == len(set(cases)) == 1216
    if rebuild:
        certs = [build(*case) for case in cases]
        file.write_text(json.dumps(certs, separators=(',', ':')) + '\n')
    certs = json.loads(file.read_text())
    assert len(certs) == len(cases)
    for (s, p), c in zip(cases, certs):
        verify(s, p, c)
    print(len(cases), 'cases,', sum(n==4 for n, _ in certs), 'on four cycles, largest total multiplicity',
          max(sum(m for _, m in z) for _, z in certs))


if __name__ == '__main__':
    import sys
    main('--build' in sys.argv)
