"""Reproducible comparisons for span_matching.py. Standard library only.

The default is a quick sample. Use --family masks or --family binary for
exhaustive checks. Half-open ranges --start and --stop can be sharded.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from few_totals import spectrum
from span_flow import linkage
from span_matching import SpanMatcher


def reference(n, edges):
    """Independent row recursion. Group partial assignments by used columns."""
    rows = defaultdict(list)
    for i, j, w in edges:
        rows[i].append((j, w))
    states = {0: {0}}
    for i in range(n):
        nxt = defaultdict(set)
        for mask, totals in states.items():
            for j, w in rows[i]:
                if not mask >> j & 1:
                    nxt[mask | (1 << j)].update(a+w for a in totals)
        states = nxt
    return states.get((1 << n)-1, set())


def check_witness(n, E, total, witness):
    assert len(witness) == n and all(0 <= i < len(E) for i in witness)
    assert sum(E[i][2] for i in witness) == total
    for side in (0, 1):
        assert sorted(E[i][side] for i in witness) == list(range(n))


def compare(n, E, stats, recode=False, endpoints=False):
    expected = reference(n, E)
    model = SpanMatcher(n, E)
    stats["graphs"] += 1
    assert bool(expected) == (model.width is not None)
    if expected:
        assert (model.low.value, -model.high.value) == (min(expected), max(expected))
        assert model.width == max(expected)-min(expected)
        stats["feasible"] += 1
    if endpoints and expected:
        for w in {min(expected), max(expected)}:
            check_witness(n, E, w, model.find(w, endpoints=False))
            stats["endpoint_tests"] += 1
    actual = model.spectrum()
    assert set(actual) == expected, (n, E, actual, expected)
    for k, sol in actual.items():
        check_witness(n, E, k, sol)
        stats["witnesses"] += 1
    if expected and model.width <= 100:
        stats["gaps"] += 1+model.width-len(expected)
    for tag in ("patterns", "pruned", "nodes", "packings", "robust_lists",
                "flat_splits", "anchor_splits", "rank_queries"):
        stats[tag] += model.stats[tag]
    if recode:
        other = spectrum(n, E)
        assert set(other) == expected, (n, E, other, expected)
        for k, sol in other.items():
            check_witness(n, E, k, sol)
        stats["recoded"] += 1


def small(seed, n=3, radix=4):
    E = []
    for i in range(n*n):
        seed, flag = divmod(seed, radix)
        if radix == 2:
            E.append((i//n, i % n, flag))
        else:
            for w in (0, 1):
                if flag >> w & 1:
                    E.append((i//n, i % n, w))
    return E


def random_edges(seed, huge=False):
    rng = Random(7673+seed)
    n = rng.randint(2, 3 if huge else 6)
    d = 10**45+911 if huge else 1
    a = [rng.randint(-9, 9)*d for _ in range(n)]
    b = [rng.randint(-9, 9)*d for _ in range(n)]
    E = []
    for i, j in product(range(n), repeat=2):
        if i != j and rng.random() > .44:
            continue
        for _ in range(1+int(rng.random() < .09)):
            noise = rng.choice((0, 0, d, 2*d-7)) if huge else rng.choice((-1, 0, 1))
            E.append((i, j, a[i]+b[j]+noise))
    return n, E


def chain(width, length, joins=False):
    """One source, one sink and many options in each intermediate level."""
    if width < 1 or length < 2:
        raise ValueError("bad dimensions")
    n = 1+(length-1)*width
    E = [(i, i, 0) for i in range(1, n)]
    levels = [[0]]+[list(range(1+i*width, 1+(i+1)*width))
                    for i in range(length-1)]+[[0]]
    for v in range(width):
        for l in range(length):
            i = levels[l][v % len(levels[l])]
            j = levels[l+1][v % len(levels[l+1])]
            E.extend([(i, j, 0), (i, j, 1)])
    if joins:
        for L in levels[1:-1]:
            if len(L) > 1:
                E.extend((i, j, 0) for i, j in zip(L, L[1:]+L[:1]))
    return n, E


def two_sources(last=17):
    E = [(0, 1, 0)]
    for j in range(2, last+1):
        E.extend(((j,j,0), (0,j,1), (0,j,0), (j,0,0), (j,0,1), (j,1,0), (j,1,1)))
    E.extend([(1,last,0), (1,last,1)])
    return last+1, E


def recombination(n):
    """Every same-index choice fails here. Re-pairing across indices works.

    There is a fixed input at 0, a fixed output at n-1, and a chain of
    unmarked arcs i -> i+1, plus the idle diagonal. Extra input at i
    and output at j use up a column and a row, respectively.
    """
    tested = 0
    for i in range(1, n-1):
        for j in range(1, n-1):
            A = [v for v in range(n) if v not in (j, n-1)]
            B = [v for v in range(n) if v not in (i, 0)]
            X = [(a,b,0) for a,u in enumerate(A) for b,v in enumerate(B)
                 if v == u or v == u+1]
            assert bool(reference(n-2, X)) == (i > j)
            tested += 1
    return tested


def structural():
    stats = Counter()
    for width, length in ((2, 2), (7, 2), (11, 2), (10, 3), (15, 3)):
        for joined in (False, True):
            n, edges = chain(width, length, joined)
            model = SpanMatcher(n, edges)
            for w in range(length+1):
                hit = model.find(w, endpoints=False)
                check_witness(n, edges, w, hit)
                stats["targets"] += 1
                stats.update(model.stats)
    n, edges = two_sources()
    model = SpanMatcher(n, edges)
    wanted = ((1,-1,0), (1,0,0), (0,-1,1))
    assert wanted in list(model.patterns(1))
    hit = model._search(wanted)
    check_witness(n, edges, 1, hit)
    assert model.stats["flat_splits"] and model.stats["robust_lists"]
    stats.update(model.stats)
    stats["targets"] += 1
    stats["recombinations"] += recombination(12)
    return stats


def conditioned(seed, stats):
    """Three fixed slots with a high-rank interior and one direct choice.

    Edges of weight 0 and 2 make the optimum dual heights unique up to
    translation. The requested pattern uses the direct edge of weight 3
    and two edges of weight 1. The occupied top row and bottom column
    leave just a reachability question for an independent oracle.
    """
    rng = Random(150822+seed)
    n = rng.randint(16, 24)
    inside = tuple(range(2, n))
    a = set(rng.sample(inside, rng.randrange(1, 4)))
    b = set(rng.sample(inside, rng.randrange(1, 4)))
    edges = [(0,1,3)]
    arcs = []
    for i in inside:
        edges.append((i,i,0))
        for j in inside:
            if i != j and rng.random() < .035:
                arcs.append((i,j))
                edges.append((i,j,0))
        for u, v in ((0,i), (1,i), (i,0), (i,1)):
            edges.extend([(u,v,0), (u,v,2)])
        edges.extend([(0,i,1),(i,1,1)])
        if i in a:
            edges.append((1,i,1))
        if i in b:
            edges.append((i,0,1))
    seen = set(a)
    todo = sorted(seen)
    for u in todo:
        for i, j in arcs:
            if i == u and j not in seen:
                todo.append(j)
                seen.add(j)
    model = SpanMatcher(n, edges)
    assert model.width == 8
    h, g, c = model.kind_of[0]
    assert c == 3 and h-g == 4
    slots = ((h,g,3), (h,h-2,1), (g+2,g,1))
    assert slots in list(model.patterns(5))
    solution = model._search(slots)
    assert bool(seen & b) == (solution is not None), (seed, a, b, arcs, solution)
    assert model.stats["robust_lists"]
    if solution is not None:
        assert 0 in solution
        check_witness(n, edges, 5, solution)
        stats["yes"] += 1
    stats["graphs"] += 1
    for tag in ("robust_lists", "flat_splits", "pruned", "anchor_splits"):
        stats[tag] += model.stats[tag]


def check_flow(seed):
    rng = Random(39884321+seed)
    n = rng.randint(1, 10)
    V = set(range(n))
    E = [(i,j) for i in range(n) for j in range(n) if rng.random() < .3]
    A = {v for v in V if rng.randrange(2)}
    B = {v for v in V if rng.randrange(2)}
    paths, cut = linkage(V, E, A, B)

    def separates(blocked):
        reached = A-set(blocked)
        todo = list(reached)
        for x in todo:
            for v, y in E:
                if v == x and y not in blocked and y not in reached:
                    todo.append(y)
                    reached.add(y)
        return not reached & B
    assert separates(cut) and len(cut) == len(paths)
    assert all(not separates(S) for k in range(len(cut)) for S in combinations(V, k))
    assert sum(map(len, paths)) == len({v for p in paths for v in p})
    for p in paths:
        assert p[0] in A and p[-1] in B
        assert all(e in E for e in zip(p, p[1:]))


def run(family, start, stop):
    stats = Counter()
    for i in range(start, stop):
        if family == "masks":
            compare(3, small(i), stats, endpoints=(i % 53 == 2))
        elif family == "binary":
            compare(4, small(i, 4, 2), stats, endpoints=(i % 101 == 2))
        elif family == "signed":
            compare(*random_edges(i), stats, endpoints=(i % 37 == 0))
        elif family == "huge":
            n, E = random_edges(i, True)
            compare(n, E, stats, recode=True)
        elif family == "conditioned":
            conditioned(i, stats)
        elif family == "flow":
            check_flow(i)
            stats["flow"] += 1
        else:
            raise ValueError("unknown family")
    return stats


if __name__ == "__main__":
    import argparse
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    sizes = {"masks":4**9, "binary":2**16, "signed":3000, "huge":600, "flow":2000, "conditioned":512}
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--family", choices=list(sizes)+["structures"])
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--stop", type=int)
    args = p.parse_args()
    if args.family in (None, "structures"):
        print("structures", dict(structural()))
    if args.family != "structures":
        for name in ([args.family] if args.family else sizes):
            end = sizes[name] if args.family else min(60, sizes[name])
            if args.stop is not None:
                end = args.stop
            if not 0 <= args.start <= end <= sizes[name]:
                raise ValueError("bad shard")
            print(name, args.start, end, dict(run(name, args.start, end)))
