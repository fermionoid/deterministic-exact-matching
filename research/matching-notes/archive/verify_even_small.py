"""Check even_small against direct enumeration of all edge subsets."""

from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv

from even_small import small


def spectrum(E):
    """Exact sizes by Gray-code traversal, with no walk or rank tests."""
    ends = [(1 << u) | (1 << v) for u, v in E]
    odd = count = mask = 0
    sizes = {0}
    for i in range(1, 1 << len(E)):
        bit = i & -i
        count += -1 if mask & bit else 1
        mask ^= bit
        odd ^= ends[bit.bit_length() - 1]
        if not odd:
            sizes.add(count)
    return sizes


def check(n, E, counts, targets=None):
    counts['graphs'] += 1
    expected = spectrum(E)
    if targets is None:
        targets = range(-1, len(E) + 2)
    for k in targets:
        found = small(n, E, k)
        assert (found is not None) == (k in expected), (n, E, k, expected, found)
        counts['targets'] += 1
        if found is None:
            continue
        assert isinstance(found, tuple) and len(found) == len(set(found)) == k
        degree = [0] * n
        for e in found:
            assert 0 <= e < len(E)
            u, v = E[e]
            degree[u] += 1
            degree[v] += 1
        assert all(d % 2 == 0 for d in degree), (n, E, k, found)
        counts['witnesses'] += 1


def main():
    full = '--full' in argv
    counts = Counter()
    for n in range(6 if full else 5):
        pairs = list(combinations(range(n), 2))
        for m in range(len(pairs) + 1):
            for E in combinations(pairs, m):
                check(n, E, counts)

    # Two triangles sharing a vertex or disconnected. A hanging edge rules
    # out a complement shortcut, so the search must support trail restarts.
    for a in (0, 3):
        check(8, [(0, 1), (2, 1), (0, 2), (a, 4), (5, 4), (a, 5), (0, 6)], counts)
    check(8, [(u, v) for u in range(4) for v in range(4, 8)], counts)
    check(4, [(0, 1), (1, 0), (2, 3), (2, 3), (0, 3)], counts)
    for n in (2, 3, 4):
        pairs = list(combinations(range(n), 2))
        for mult in product(range(3), repeat=len(pairs)):
            if 2 not in mult or (n == 4 and not full):
                continue
            E = [uv for uv, times in zip(pairs, mult) for _ in range(times)]
            check(n, E, counts, range(-1, min(7, len(E)) + 2))
            counts['multigraphs from multiplicities'] += 1
    rng = Random(49117)
    for _ in range(180 if full else 40):
        n = rng.randrange(5, 11)
        pairs = list(combinations(range(n), 2))
        E = rng.sample(pairs, rng.randrange(4, min(15, len(pairs)) + 1))
        E = [(u, v) if rng.randrange(2) else (v, u) for u, v in E]
        check(n, E, counts, range(min(6, len(E)) + 1))
        if len(E) <= 12:
            check(n, E + rng.choices(E, k=3), counts, range(7))
    print(dict(counts))


if __name__ == '__main__':
    main()
