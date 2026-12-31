"""Independent PM enumeration for mirror_short. Use --full for larger sweeps."""
from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv
from unittest.mock import patch

if __package__:
    from . import mirror_short
else:
    import mirror_short


def all_pm(n, E):
    adj = [[] for _ in range(n)]
    for e, (u, v, _) in enumerate(E):
        if u != v:
            adj[u].append((v, e))
            adj[v].append((u, e))

    def visit(free, ids, value):
        if not free:
            yield tuple(sorted(ids)), value
            return
        u = min(free)
        for v, e in adj[u]:
            if v in free:
                yield from visit(free - {u, v}, ids + (e,), value + E[e][2])

    return dict(visit(set(range(n)), (), 0))


def check(n, E, q, stats, every_base=False, base=None):
    table = all_pm(n, E)
    stats["graphs"] += 1
    if not table:
        stats["no PM"] += 1
        return
    for A in (table if every_base else [base if base is not None else next(iter(table))]):
        stats["bases"] += 1
        dist = {M: len(set(A) - set(M)) for M in table}
        best = {}
        for M, w in table.items():
            best[w % q] = min(best.get(w % q, n + 1), dist[M])
        for R in range(-1, n // 2 + 2):
            near = mirror_short.short(n, iter(E), reversed(A), q, R)
            stats["short calls"] += 1
            assert set(near) == {r for r, d in best.items() if d <= R}, (n, E, A, q, R, near)
            for r, M in near.items():
                assert M in table and table[M] % q == r and dist[M] == best[r], (n, E, A, q, R, r, M)
                stats["nearest witnesses"] += 1
        targets = range(q) if q <= 15 else sorted(set(best) | {0, q - 1})
        for r in targets:
            M = mirror_short.decide(n, iter(E), reversed(A), q, r - 2 * q)
            stats["decide calls"] += 1
            assert (M is None) == (r not in best), (n, E, A, q, r, M)
            if M is not None:
                assert M in table and table[M] % q == r
                stats["decision witnesses"] += 1


def adaptive(stats):
    # A 22-cycle has no other PM until radius 11, beyond the first two rounds.
    n = 22
    E = [(i, (i + 1) % n, i % 2) for i in range(n)]
    A = tuple(range(0, n, 2))
    with patch.object(mirror_short, "sparse", wraps=mirror_short.sparse) as sparse:
        assert mirror_short.decide(n, E, A, 3, 2) == tuple(range(1, n, 2))
        assert [c.args[-1] for c in sparse.call_args_list] == [1, 2]
    stats["multi-round"] += 1
    # Mod 6 and mod 3 have two obligatory exceptions, while mod 2 excludes 1.
    n = 10
    E = [(i, i + 1, 0) for i in range(0, n, 2)] + [(1, 0, 2), (2, 3, 4)]
    A = tuple(range(5))
    with patch.object(mirror_short, "sparse", wraps=mirror_short.sparse) as sparse:
        assert mirror_short.decide(n, E, A, 6, 1) is None
        assert [c.args[-2] for c in sparse.call_args_list] == [6, 3, 2]
    stats["proper divisor exclusions"] += 1


def main():
    full = "--full" in argv
    stats = Counter()
    adaptive(stats)
    check(0, [], 3, stats)
    q = (1 << 137) + 42
    check(4, [(1, 0, -q), (0, 1, -q - 1), (2, 3, 1 << 402), (2, 2, -1),
              (0, 3, 5), (2, 1, -2), (1, 3, 9), (0, 2, -8)], q, stats, True)
    # Each pair is absent, has one color, or has both parallel copies.
    for n in (2, 4):
        pairs = list(combinations(range(n), 2))
        for k, pattern in enumerate(product(range(4 if full else 3), repeat=len(pairs))):
            E = [(u, v, w) for (u, v), mask in zip(pairs, pattern)
                 for w in (0, 1) if mask & (1 << w)]
            check(n, E, 1 + k % 6, stats, True)
    if full:
        # Every simple graph on six labelled vertices with fixed signed costs.
        pairs = list(combinations(range(6), 2))
        for mask in range(1 << len(pairs)):
            E = [(v, u, (3 * i + u) % 11 - 5) for i, (u, v) in enumerate(pairs)
                 if mask & (1 << i)]
            check(6, E, 2 + mask % 6, stats)

    rng = Random(640432)
    for n in (6, 8, 10, 12):
        for i in range(45 if full else 4):
            def weight():
                return rng.randrange(-18, 19) if i % 2 else rng.randrange(-2**121, 2**121)
            E = [(u, u + 1, weight()) for u in range(0, n, 2)]
            E += [(rng.randrange(n), rng.randrange(n), weight()) for _ in range(n + 4)]
            rng.shuffle(E)
            base = rng.choice(list(all_pm(n, E)))
            check(n, E, rng.randint(2, 10), stats, base=base)

    for args in [(1, [], (), 2, 1), (0, [], (), 0, 1), (0, [], (), 3, 1.5),
                 (2, [(0, 1, 1)], (), 2, 1), (2, [(0, 1, 1)], (1,), 2, 1),
                 (2, [(0, 1, 1)], (0, 0), 2, 1), (2, [(0, 0, 1)], (0,), 2, 1),
                 (2, [(0, 2, 2)], (0,), 2, 1), (2, [(0, 1, 0.1)], (0,), 2, 1)]:
        for func in (mirror_short.short, mirror_short.decide):
            try:
                func(*args)
            except ValueError:
                stats["invalid inputs"] += 1
            else:
                raise AssertionError((func, args))
    print(dict(stats))


if __name__ == "__main__":
    main()
