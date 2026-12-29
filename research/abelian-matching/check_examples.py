"""Independent enumeration routines for three specific proposed arguments."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


def forbidden_witness():
    weights = {(i, i): 0 for i in range(5)}
    for i in range(1, 5):
        weights[0, i] = weights[i, 0] = 0
        weights[i, i % 4 + 1] = 1
    totals = Counter()
    for perm in permutations(range(5)):
        if all(pair in weights for pair in enumerate(perm)):
            totals[sum(weights[pair] for pair in enumerate(perm))] += 1
    assert totals == {0: 5, 1: 4, 2: 4, 3: 4, 4: 1}
    forbidden = {0, 1}
    assert max(totals) % 4 in forbidden
    assert any(t % 4 not in forbidden for t in totals)
    print("lifted totals", sorted(totals.items()))


def exceptions():
    columns = [
        [(0, 0), (1, 0), (2, 1)],
        [(1, 0), (0, 3), (3, 0)],
        [(2, 0), (3, 0), (4, 1)],
        [(3, 0), (1, 1), (2, 3)],
    ]
    support = [set() for _ in range(5)]
    count = 0
    for assignment in product(*columns):
        missed = set(range(5)) - {i for i, _ in assignment}
        if len(missed) == 1:
            support[missed.pop()].add(sum(c for _, c in assignment) % 4)
            count += 1
    bad = [
        {(s + c) % 4 for i, c in col for s in support[i]} - support[j]
        for j, col in enumerate(columns)
    ]
    assert count == 17
    assert bad == [{1}, {2, 3}, {3}, {1}]
    print("column covers", count, "exceptions", [sorted(b) for b in bad])


def spectrum_oracle(edges, n):
    """Return a function of a vertex bitmask, with bit k for red count k."""
    neighbors = [[] for _ in range(n)]
    for i, j, red in edges:
        neighbors[i].append((1 << j, red))
        neighbors[j].append((1 << i, red))

    @lru_cache(None)
    def spectrum(mask):
        if not mask:
            return 1
        first = mask & -mask
        rest = mask ^ first
        result = 0
        for other, red in neighbors[first.bit_length() - 1]:
            if rest & other:
                result |= spectrum(rest ^ other) << red
        return result

    return spectrum


def padding():
    cases = feasible = deletions = 0
    for coloring in product((-1, 0, 1), repeat=6):
        pairs = combinations(range(4), 2)
        original = [(u, v, c) for (u, v), c in zip(pairs, coloring) if c >= 0]
        target = spectrum_oracle(original, 4)(15)
        core = []
        n = 4
        for u, v, red in original:
            if red:
                core.extend([(u, n, 1), (n, n + 1, 0), (n + 1, v, 1)])
                n += 2
            else:
                core.append((u, v, 0))
        # Use minimal padding here. The asymptotic degree estimate is separate.
        a = 3
        size = n + 2 * a
        padded = core + [(n, n + 1, 1)]
        padded.extend(
            (i, j, int(4 <= i < n)) for i in range(n + a) for j in range(n + a, size)
        )
        pm = spectrum_oracle(padded, size)
        all_vertices = (1 << size) - 1
        full = pm(all_vertices)
        even = sum(((full >> (2 * k)) & 1) << k for k in range(size // 4 + 1))
        assert even == target
        cases += 1
        if target:
            feasible += 1
            for i, j in combinations(range(size), 2):
                assert pm(all_vertices ^ (1 << i) ^ (1 << j))
                deletions += 1
        pm.cache_clear()
    print("padding", cases, "matchable", feasible, "pair deletions", deletions)


if __name__ == "__main__":
    forbidden_witness()
    exceptions()
    padding()
