"""Independent exhaustive checks for residue_cut. Run with --full for n=3."""
from collections import Counter
from itertools import product
from random import Random
from sys import argv

from residue_cut import short, short_exact, sparse


def all_pm(n, E):
    rows = [[] for _ in range(n)]
    for e, (u, _, _) in enumerate(E):
        rows[u].append(e)
    return {M: sum(E[e][2] for e in M) for M in product(*rows)
            if len({E[e][1] for e in M}) == n}


def needed(n, E, q):
    """Enumerate row potentials, optimizing each column by its modal value."""
    if not n:
        return 0
    best = len(E)
    for tail in product(range(q), repeat=n - 1):
        row = (0,) + tail
        columns = [Counter() for _ in range(n)]
        for u, v, w in E:
            columns[v][(w - row[u]) % q] += 1
        best = min(best, len(E) - sum(max(c.values(), default=0) for c in columns))
        if not best:
            break
    return best


def check(n, E, q, stats, exceptions=None):
    stats['graphs'] += 1
    expected = all_pm(n, E)
    if exceptions is None:
        exceptions = needed(n, E, q)
    for s in range(max(0, exceptions - 1), exceptions + 2):
        result = sparse(n, E, q, s)
        stats['sparse tests'] += 1
        if s < exceptions:
            assert result is None, (E, q, s, result)
            stats['no certificate'] += 1
            continue
        assert result is not None and set(result) == {x % q for x in expected.values()}
        if not result:
            stats['certified empty'] += 1
        for r, M in result.items():
            assert M in expected and expected[M] % q == r
            stats['witnesses'] += 1
    if not expected:
        return
    base = tuple(reversed(next(iter(expected))))
    distance = {M: len(set(base) - set(M)) for M in expected}
    binary = all(w in (0, 1) for _, _, w in E)
    for R in range(-1, n + 2):
        near = {M: x for M, x in expected.items() if distance[M] <= R}
        result = short(n, E, base, q, R)
        stats['short tests'] += 1
        assert set(result) == {x % q for x in near.values()}, (E, base, q, R, result, near)
        for r, M in result.items():
            assert M in near and near[M] % q == r
            stats['witnesses'] += 1
        if binary:
            for target in range(-1, n + 2):
                M = short_exact(n, E, base, target, R)
                stats['exact tests'] += 1
                assert (M is not None) == (target in near.values()), (E, base, R, target)
                if M is not None:
                    assert M in near and near[M] == target
                    stats['witnesses'] += 1


def main():
    counts = Counter()
    check(0, [], 1, counts)
    # No PM and conflicting parallel edges distinguish None from {}.
    check(2, [(0, 0, 0), (0, 0, 1)], 4, counts)
    check(2, [(0, 1, 0), (0, 1, 1), (1, 0, 1), (1, 0, 0)], 4, counts)
    q = (1 << 137) + 42
    check(2, [(0, 0, -q), (1, 1, q + 1), (0, 1, 0), (1, 0, -2)], q, counts, 1)
    for n in (1, 2, 3) if '--full' in argv else (1, 2):
        vals = (None, 0, 1) if n == 3 else (None, -1, 0, 1)
        for i, w in enumerate(product(vals, repeat=n*n)):
            E = [(e // n, e % n, x) for e, x in enumerate(w) if x is not None]
            check(n, E, 1 + i % 4, counts)
    rng = Random(620016)
    for n in range(1, 7):
        for i in range(45 if '--full' in argv else 5):
            def weight():
                return rng.randrange(-18, 19) if i % 2 else rng.randrange(2)
            cols = list(range(n))
            rng.shuffle(cols)
            E = [(u, v, weight()) for u, v in enumerate(cols)]
            for _ in range(n + 3):
                E.append((rng.randrange(n), rng.randrange(n), weight()))
            rng.shuffle(E)
            check(n, E, 2 + i % 4, counts)
    for call in [lambda: sparse(0, [], 0, 0), lambda: sparse(0, [], 3, -1),
                 lambda: short(1, [], (), 1, 1),
                 lambda: short(2, [(0, 0, 0), (1, 0, 0)], (1, 0), 2, 0),
                 lambda: short_exact(1, [(0, 0, -1)], (0,), 0, 1)]:
        try:
            call()
        except ValueError:
            counts['invalid inputs'] += 1
        else:
            raise AssertionError("expected ValueError")
    print(dict(counts))


if __name__ == '__main__':
    main()
