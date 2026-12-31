"""Section 98. Independent enumeration of all costs on the original graph.

Run with python3 -B verify_hot_modules.py. Add --force to exercise the large
module algorithm on the three-row hand cases, including the short-record
branch of flat_menu. The oracle uses no matching algorithm from the solver.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random


def costs(n, edges):
    adj = [[] for _ in range(n)]
    for u, v, c in edges:
        assert 0 <= u < n and 0 <= v < n and u != v and c in (0, 1)
        adj[u].append((1 << v, c))
        adj[v].append((1 << u, c))

    @lru_cache(None)
    def search(live):
        if not live:
            return 1
        bit = live & -live
        ans = 0
        for other, c in adj[bit.bit_length() - 1]:
            if other & live:
                ans |= search(live ^ bit ^ other) << c
        return ans

    mask = search((1 << n) - 1)
    search.cache_clear()
    return {c for c in range(n // 2 + 1) if mask >> c & 1}


def check_witness(n, edges, rows, blocks, value, ids, counts):
    assert isinstance(ids, tuple) and len(set(ids)) == len(ids)
    assert all(isinstance(i, int) and 0 <= i < len(edges) for i in ids)
    used = [edges[i] for i in ids]
    assert sorted(v for x, y, _ in used for v in (x, y)) == list(range(n))
    assert sum(c for x, y, c in used) == value <= len(rows)
    active = red_blocks = 0
    for ordinary, special in blocks:
        r = s = m = 0
        for x, y, c in used:
            if c:
                if x in ordinary:
                    assert y in ordinary
                    m += 1
            elif x in special or y in special:
                r += int(x in rows or y in rows)
            else:
                # An ordinary blue edge inside the block uses TWO exits.
                s += int(x in ordinary) + int(y in ordinary)
        assert s + 2 * m == 1 + r, (ordinary, special, r, s, m)
        active += int(r > 0)
        red_blocks += int(m > 0)
        if m >= 2:
            counts["multi-red blocks"] += 1
            counts["multi-red with ordinary exit"] += int(s > 0)
        if r >= 3 and m == 1:
            counts["large one-red blocks"] += 1
    counts["several active blocks"] += int(active > 1)
    counts["several red blocks"] += int(red_blocks > 1)
    counts["witnesses"] += 1


def subsets(items):
    items = tuple(items)
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def path_blocks(lengths, k, extra=0):
    """lengths gives the number of special vertices in each block."""
    edges, blocks = [], []
    first = 0
    for t in lengths:
        O = list(range(first, first + 2 * t + 1, 2))
        T = list(range(first + 1, first + 2 * t + 1, 2))
        blocks.append((O, T))
        edges.extend((i, i + 1, 0) for i in range(first, first + 2 * t))
        first += 2 * t + 1
    return first + k + extra, edges, list(range(first, first + k)), blocks


def forced_split(k, reverse=False):
    """Two identical paths. One original block alone cannot use all k rows."""
    assert k in (2, 3)
    n, edges, rows, blocks = path_blocks([k, k], k, k)
    for O, T in blocks:
        edges.append((O[0], O[-1], 1))
        edges.extend((row, t, 0) for row, t in zip(rows, T))
    A, B = (O for O, T in blocks)
    # Pair split: A has no ordinary exit. B uses two, one interior and
    # either the first or the last point, forcing opposite row assignments.
    if k == 2:
        edges.extend([(B[1], n - 1, 0), (B[-1 if reverse else 0], n - 2, 0)])
    else:
        # Tree split: A uses a single interior point. B uses an end and
        # the other interior point. A has two rows and B has one.
        edges.append((A[2 if reverse else 1], n - 1, 0))
        edges.extend([(B[-1 if reverse else 0], n - 2, 0),
                      (B[1 if reverse else 2], n - 3, 0)])
    return n, edges, rows, blocks


def concentrated(k):
    """All rows are compulsory. Parallel blue edges allow all smaller costs."""
    n, edges, rows, blocks = path_blocks([k], k, (k + 1) % 2)
    O, T = blocks[0]
    edges.extend((x, y, 0) for x, y in zip(rows, T))
    for i in range(0, k, 2):
        edges.extend([(O[i], O[i + 1], 1), (O[i + 1], O[i], 0)])
    if k % 2 == 0:
        edges.append((n - 1, O[-1], 0))
    return n, edges, rows, blocks


def basic_cases():
    yield "empty", (0, [], [], []), {0}
    yield "ordinary only", (4, [(0, 1, 0), (2, 3, 0)], [], []), {0}
    yield "infeasible", (4, [(0, 1, 0), (0, 2, 0)], [], []), set()
    yield "unserved rows", path_blocks([], 2), set()
    n, E, R, B = path_blocks([0, 0], 0)
    yield "no special points", (n, E + [(0, 1, 0)], R, B), {0}
    for k in (2, 3):
        for reverse in (False, True):
            yield "split " + str(k), forced_split(k, reverse), {1}
    for k in (1, 2, 3, 4):
        yield "concentrated " + str(k), concentrated(k), set(range((k + 1) // 2 + 1))
    # A star rather than a path. Every row can use two special points.
    rows = [7, 8, 9]
    O, T = [0, 1, 2, 3], [4, 5, 6]
    edges = [(x, y, 0) for i, y in enumerate(T) for x in (0, i + 1)]
    edges += [(r, y, 0) for i, r in enumerate(rows) for y in (T[i], T[(i + 1) % 3])]
    edges += [(0, 2, 1), (3, 1, 1), (2, 0, 0), (1, 3, 0), (2, 0, 1)]
    yield "nonpath multi-red", (10, edges, rows, [(O, T)]), {0, 1, 2}
    # A larger blue support, a genuine spare special vertex, and a fixed
    # one-red, two-exit state that cannot be replaced by a smaller group.
    n, E, R, B = path_blocks([4], 3, 2)
    O, T = B[0]
    E += [(x, t, 0) for x in R for t in T]
    E += [(O[0], O[-1], 1), (O[1], n - 2, 0), (O[3], n - 1, 0)]
    yield "three rows with spare", (n, E, R, B), {1}


def exhaustive_cases():
    # Every simple O--T core on 3+2 with all ordinary deletions feasible.
    # For two specials this is exactly both degrees >= 2 and union size 3.
    O, T = [0, 1, 2], [3, 4]
    neighborhoods = [set(S) for S in subsets(O) if len(S) >= 2]
    for A, B in product(neighborhoods, repeat=2):
        if len(A | B) != 3:
            continue
        core = [(v, 3, 0) for v in A] + [(v, 4, 0) for v in B]
        for red in subsets(combinations(O, 2)):
            E = core + [(x, y, 1) for x, y in red]
            for hot in subsets(product((5, 6), T)):
                ext = [(x, y, 0) for x, y in hot] + [(7, 0, 0)]
                yield "3+2 core", (8, E + ext, [5, 6], [(O, T)]), None
    # Two triangles with arbitrary red masks, every row incidence and
    # every ordinary cross-edge subset.
    n, E, R, B = path_blocks([1, 1], 2)
    for red in subsets([(0, 2, 1), (3, 5, 1)]):
        for hot in subsets(product(R, (1, 4))):
            for ext in subsets(product((0, 2), (3, 5))):
                edges = E + list(red) + [(x, y, 0) for x, y in hot + ext]
                yield "two triangles", (n, edges, R, B), None


def random_case(rng, k):
    lengths = [rng.randrange(1, 4) for _ in range(rng.choice((1, 2)))]
    extra = (len(lengths) + k) % 2 + 2 * rng.randrange(2)
    n, _, rows, blocks = path_blocks(lengths, k, extra)
    edges = []
    ordinary = list(range(n - extra, n))
    for O, T in blocks:
        ordinary.extend(O)
        # A subdivided tree guarantees the blue deletion property. The
        # other blue incidences are free to destroy this tree structure.
        rng.shuffle(O)
        for j, t in enumerate(T, 1):
            must = [O[j], rng.choice(O[:j])]
            edges.extend((u, t, 0) for u in O if u in must or not rng.randrange(3))
            edges.extend((x, t, 0) for x in rows if not rng.randrange(2))
        edges.extend((u, v, 1) for u, v in combinations(O, 2) if not rng.randrange(2))
    edges.extend((u, v, 0) for u, v in combinations(ordinary, 2) if not rng.randrange(3))
    if edges:
        edges.append(rng.choice(edges))
    order = list(range(n))
    rng.shuffle(order)
    edges = [(order[x], order[y], c) if rng.randrange(2) else (order[y], order[x], c)
             for x, y, c in edges]
    rng.shuffle(edges)
    return (n, edges, [order[x] for x in rows],
            [([order[x] for x in O], [order[x] for x in T]) for O, T in blocks])


def cases():
    yield from basic_cases()
    yield from exhaustive_cases()
    rng = Random(987301)
    for k, repetitions in enumerate((55, 100, 150, 8)):
        for _ in range(repetitions):
            yield "random " + str(k), random_case(rng, k), None


def check_large_branch(solve):
    """Force each of the two menu implementations on the same instances."""
    from unittest.mock import patch
    if __package__:
        from . import flat_menu
    else:
        import flat_menu
    original = flat_menu.menus
    tests = [case for case in basic_cases() if len(case[1][2]) == 3]
    # Columns 0 and 11 have the same short-record colors modulo seven.
    # One of them must go to 7, and only 11 can exit to the forced leaf.
    O, T, R = [0, 2, 4, 6, 11], [1, 3, 5, 7], [9, 10, 8]
    E = [(0, 7, 0), (11, 7, 0), (2, 6, 1), (11, 13, 0), (4, 12, 0)]
    for j in range(3):
        E.extend((v, T[j], 0) for v in (O[j], O[j + 1], R[j]))
    tests.append(("mixed slot", (14, E, R, [(O, T)]), {1}))
    for force in (False, True):
        events, counts = Counter(), Counter()

        def injected(*args, **kwargs):
            events["menu calls"] += 1
            kwargs["force"] = force
            for menu in original(*args, **kwargs):
                events["menus"] += 1
                if any(len(X) > 1 for X in menu):
                    events["nonsingleton menus"] += 1
                yield menu

        with patch.object(flat_menu, "menus", injected):
            for label, graph, expected in tests:
                n, edges, rows, blocks = graph
                local = Counter()
                answer = solve(n, edges, rows, blocks, stats=local, small_limit=0)
                assert set(answer) == expected == costs(n, edges), (label, graph, answer)
                for value, ids in answer.items():
                    check_witness(n, edges, rows, blocks, value, ids, counts)
                counts["graphs"] += 1
                events.update(local)
        assert events["menu calls"] and events["split tree"] and events["success multi"]
        assert not force or events["nonsingleton menus"]
        print("small_limit=0, force=" + str(force), counts, events, flush=True)


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--force", action="store_true",
                        help="also test both menu branches on the three-row hand cases")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("The checks need assertions enabled")
    if __package__:
        from .hot_modules import solve
    else:
        from hot_modules import solve
    counts, events = Counter(), Counter()
    for label, graph, expected in cases():
        n, edges, rows, blocks = graph
        assert n <= 22
        truth = costs(n, edges)
        if expected is not None:
            assert truth == expected, (label, graph, truth, expected)
        local = Counter()
        answer = solve(n, edges, rows, blocks, stats=local)
        assert set(answer) == truth, (label, graph, answer, truth, local)
        for value, ids in answer.items():
            check_witness(n, edges, rows, blocks, value, ids, counts)
        counts["graphs"] += 1
        counts["empty spectra"] += int(not truth)
        counts["several costs"] += int(len(truth) > 1)
        counts["row count >= 3"] += int(len(rows) >= 3)
        for key in ("split pair", "split tree"):
            events[key] += local[key]
    assert counts["multi-red blocks"] and counts["multi-red with ordinary exit"]
    assert counts["large one-red blocks"] and counts["several red blocks"]
    assert events["split pair"] and events["split tree"]
    print(counts)
    print(events, flush=True)
    if args.force:
        check_large_branch(solve)


if __name__ == "__main__":
    main()
