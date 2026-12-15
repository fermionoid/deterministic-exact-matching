"""Compare signed selection, the full solver and simple cycles with enumeration."""
from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv

if __package__:
    from .regular_middle import _adjust, _cycles, solve
    from .verify_mirror_short import all_pm
else:
    from regular_middle import _adjust, _cycles, solve
    from verify_mirror_short import all_pm


def adjacency(n, edges):
    result = [[] for _ in range(n)]
    for i, (x, y, _) in enumerate(edges):
        if x != y:
            result[x].append((y, i))
            result[y].append((x, i))
    return result


def connected(edges, ids):
    if not ids:
        return False
    active = {v for i in ids for v in edges[i][:2]}
    seen = {min(active)}
    while True:
        before = len(seen)
        for i in ids:
            x, y, _ = edges[i]
            if x in seen or y in seen:
                seen.update([x, y])
        if len(seen) == before:
            return seen == active


def check(n, E, stats, rng):
    table = all_pm(n, E)
    targets = set(table.values())
    for r in range(n//2 + 1):
        run = {}
        M = solve(n, E, r, run)
        assert (M is not None) == (r in targets), (n, E, r, M)
        if M is not None:
            assert table[tuple(sorted(M))] == r
            stats["witnesses"] += 1
        stats[run["method"]] += 1
        stats["decisions"] += 1
    stats["graphs"] += 1
    if not table or not n:
        return
    base = rng.choice(sorted(table))
    adj = adjacency(n, E)
    for R in {1, max(1, n//4), n//2}:
        expected = {}
        for M, value in table.items():
            ids = frozenset(base).symmetric_difference(M)
            if len(ids) <= 2 * R and connected(E, ids):
                expected[ids] = value - table[base]
        visits = list(_cycles(adj, E, base, R, set()))
        actual = {frozenset(ids): gain for gain, ids in visits}
        assert len(actual) == len(visits) and actual == expected, (n, E, base, R)
        stats["cycle tables"] += 1
        stats["cycles"] += len(visits)


def product_cycles(deltas):
    E, base = [], []
    n = 0
    for h in deltas:
        size = abs(h)
        for j in range(size):
            base.append(len(E))
            E.append((n+2*j, n+2*j+1, int(h < 0)))
            E.append((n+2*j+1, n+(2*j+2)%(2*size), int(h > 0)))
        n += 2*size
    return n, E, base


def main():
    rng = Random(276)
    stats = Counter()
    full = "--full" in argv
    for n in [0, 2, 4]:
        pairs = list(combinations(range(n), 2))
        for colors in product((-1, 0, 1), repeat=len(pairs)):
            check(n, [(x, y, c) for (x, y), c in zip(pairs, colors) if c >= 0], stats, rng)
    for n in range(6, 17 if full else 13, 2):
        for _ in range(110 if full else 10):
            pairs = []
            for _ in range(2 + rng.randrange(2)):
                vertices = list(range(n))
                rng.shuffle(vertices)
                pairs.extend(zip(vertices[::2], vertices[1::2]))
            E = [(x, y, rng.randrange(2)) for x, y in pairs]
            if rng.randrange(2) == 0:
                E.append((0, 0, 1))
            check(n, E, stats, rng)
    for k in (8, 12, 16):
        for _ in range(55 if full else 4):
            E = [(i, (i+1)%(2*k), i%2) for i in range(2*k)]
            for side in (0, 1):
                V = list(range(side, 2*k, 2))
                rng.shuffle(V)
                E.extend((x, y, 1) for x, y in zip(V[::2], V[1::2]))
            # Test the half target without an exponential sweep of all other targets.
            table = all_pm(2*k, E)
            run = {}
            M = solve(2*k, E, k//2, run)
            assert (M is not None) == (k//2 in set(table.values()))
            if M is not None:
                assert table[tuple(sorted(M))] == k//2
            stats["half cases"] += 1
            stats["half " + run["method"]] += 1
    for deltas in ([5,-3], [-5,3], [6,6,-11], [4,4,-3,-3]):
        n, E, base = product_cycles(deltas)
        target = sum(E[i][2] for i in base) + sum(deltas)
        run = Counter()
        M = _adjust(adjacency(n, E), E, base, target, max(map(abs,deltas)), run)
        assert run["flips"] == len(deltas) and all_pm(n, E)[M] == target
        stats["mixed sign"] += 1
    print(dict(stats))


if __name__ == "__main__":
    main()
