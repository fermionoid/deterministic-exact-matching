"""Run with python3 -B check_odd_cycles.py. Uses only the standard library."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from odd_cycles import close_forests, reduce_graph


def matchings(n, edges):
    """Independent edge-ID enumeration. Branch at a free minimum-degree vertex."""
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if u != v:
            adj[u].append((v, i))
            adj[v].append((u, i))

    def search(free):
        if not free:
            yield ()
            return
        best = None
        for u in free:
            row = [(v, i) for v, i in adj[u] if v in free]
            if not row:
                return
            if best is None or len(row) < len(best):
                pivot, best = u, row
                if len(row) == 1:
                    break
        for v, i in best:
            for rest in search(free - {pivot, v}):
                yield (i,) + rest

    yield from search(set(range(n)))


def cycle(order):
    return {tuple(sorted((order[i - 1], x))) for i, x in enumerate(order)}


def odd_gaps(order, kept):
    positions = [i for i, x in enumerate(order) if x in kept]
    return bool(positions) and all(
        (b - a) % 2
        for a, b in zip(positions, positions[1:] + [positions[0] + len(order)])
    )


def core_counts(reduction):
    """Enumerate the expanded graph before closing the two forests."""
    h = reduction.h
    pairs = [(v, h + v) for v in range(h)]
    pairs.extend(reduction.first)
    pairs.extend((h + u, h + v) for u, v in reduction.second)
    out = Counter()
    for solution in matchings(2 * h, pairs):
        omitted = frozenset(range(h)).difference(solution)
        out[omitted] += 1
    return out


def roundtrip(reduction, answers, counts):
    pi, k = reduction.permutation()
    size = len(pi)
    assert sorted(pi) == list(range(size))
    assert k % 2 and size % 2 and k == size - reduction.t
    assert not cycle(pi) & cycle(range(size))
    counts["completed"] += 1
    counts["max_size"] = max(counts["max_size"], size)
    for answer in answers:
        kept = set(reduction.lift(answer))
        assert len(kept) == k and odd_gaps(range(size), kept) and odd_gaps(pi, kept)
        assert reduction.project(kept) == answer
        counts["roundtrips"] += 1


def check_source(n, edges, complete, counts):
    answers = list(matchings(n, [e[:2] for e in edges]))
    core = core_counts(reduce_graph(n, edges, 0))
    counts["graphs"] += 1
    counts["core_matchings"] += sum(core.values())
    for r in range(n // 2 + 1):
        reduction = reduce_graph(n, edges, r)
        exact = [tuple(sorted(m)) for m in answers if sum(edges[i][2] for i in m) == r]
        expected = Counter(frozenset(reduction.omitted_core(m)) for m in exact)
        actual = Counter({s: c for s, c in core.items() if len(s) == reduction.t})
        assert expected == actual and len(expected) == len(exact)
        counts["targets"] += 1
        counts["solutions"] += len(exact)
        if complete:
            roundtrip(reduction, exact, counts)


def check_closure(h, first, second, cutoff, counts):
    orders = close_forests(h, first, second, cutoff)
    size = len(orders[0])
    assert size == h + 8 * (cutoff + 2) * (2 * h - len(first) - len(second))
    assert all(sorted(order) == list(range(size)) for order in orders)
    assert cycle(orders[0]) & cycle(orders[1]) == set(first) & set(second)
    # A simple alternating cycle through a new label can always be
    # traversed from there taking the first color first. Allow repetitions
    # in this test and check all even return lengths through the cutoff.
    steps = []
    for order in orders:
        adj = [[] for _ in order]
        for u, v in cycle(order):
            adj[u].append(v)
            adj[v].append(u)
        steps.append(adj)
    for start in range(h, size):
        reachable = {start}
        for j in range(cutoff):
            reachable = {v for u in reachable for v in steps[j % 2][u]}
            if j % 2:
                assert start not in reachable
    counts["closures"] += 1
    counts["new_starts"] += size - h


def check_small_cycles(counts):
    for size in (5, 7):
        first = tuple(range(size))
        for tail in permutations(first[1:]):
            if tail[0] > tail[-1]:
                continue
            second = (0,) + tail
            pairs = [(v, size + v) for v in first] + sorted(cycle(first))
            pairs.extend((size + u, size + v) for u, v in sorted(cycle(second)))
            actual = Counter()
            minimum = Counter()
            for m in matchings(2 * size, pairs):
                kept = frozenset(i for i in m if i < size)
                actual[kept] += 1
                if len(kept) == 1:
                    minimum.update(m)
            expected = {
                frozenset(s)
                for k in range(1, size + 1)
                for s in combinations(first, k)
                if odd_gaps(first, s) and odd_gaps(second, s)
            }
            assert actual == Counter(expected)
            assert all(
                minimum[i] == (1 if i < size else (size - 1) // 2)
                for i in range(len(pairs))
            )
            counts["odd_pairs"] += 1


def reject(f, arg):
    try:
        f(arg)
    except ValueError:
        return
    raise AssertionError("invalid witness accepted")


def main():
    if not __debug__:
        raise RuntimeError("run without -O so that checks are enabled")
    counts = Counter()
    rng = Random(194754022)
    for n in (2, 4):
        pairs = list(combinations(range(n), 2))
        for j, colors in enumerate(product((-1, 0, 1), repeat=len(pairs))):
            edges = [(u, v, c) for (u, v), c in zip(pairs, colors) if c >= 0]
            if len({v for e in edges for v in e[:2]}) == n:
                check_source(n, edges, n == 2 or j % 41 == 0, counts)
    for n in (2, 4, 6, 8):
        for j in range(12):
            edges = [(i, i + 1, rng.randrange(2)) for i in range(0, n, 2)]
            edges.extend(
                (*rng.sample(range(n), 2), rng.randrange(2))
                for _ in range(rng.randrange(1, 6))
            )
            check_source(n, edges, j == 0, counts)
    forests = [
        f for k in range(3) for f in combinations(list(combinations(range(3), 2)), k)
    ]
    for first, second in product(forests, repeat=2):
        check_closure(3, first, second, 4, counts)
    for _ in range(10):
        paths = [rng.sample(range(9), 9) for _ in range(2)]
        a, b = [
            [tuple(sorted(e)) for e in zip(path, path[1:]) if rng.randrange(3)]
            for path in paths
        ]
        check_closure(9, a, b, rng.randint(6, 24), counts)
    check_small_cycles(counts)

    # A solution beyond the cutoff need not come from the core.
    a, b = close_forests(1, (), (), 0)
    kept = set(a) - {1, 0, 19, 22, 25, 28, 31, 32}
    assert len(a) == 33 and odd_gaps(a, kept) and odd_gaps(b, kept)

    empty = reduce_graph(0, (), 0)
    assert empty.project(empty.lift(())) == ()
    for case in [
        (0, [], 1),
        (3, [(0, 1, 0), (1, 2, 1)], 1),
        (1 << 85, [(0, 1, 0)], 0),
        (2, [(0, 1, 0)], 1 << 70),
        (2, [(0, 1, 0)], -1),
    ]:
        reduction = reduce_graph(*case)
        pi, k = reduction.permutation()
        assert k == len(pi) - 2 and not cycle(pi) & cycle(range(len(pi)))
        reject(reduction.lift, ())
    edges = [(0, 0, 1), (1, 0, 1), (0, 1, 1), (0, 1, 0)]
    parallel = reduce_graph(2, iter(edges), 1)
    for m in [(1,), (2,)]:
        assert parallel.project(parallel.lift(m)) == m
    for bad in [(), (0,), (3,), (1, 1), (-1,), (4,)]:
        reject(parallel.lift, bad)
    kept = parallel.lift((1,))
    reject(parallel.project, kept[1:])
    reject(parallel.project, kept[1:] + (kept[-1],))
    print(" ".join(f"{key}={counts[key]}" for key in sorted(counts)))
    print("All checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without -O")
    main()
