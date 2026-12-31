"""Exhaustive spectra, all starting witnesses, and direct checks of gap tests."""
from itertools import combinations
from random import Random

from endpoint_motion import (spectrum, successor, certified_bound, _arrangements,
                             _cannot_split, red_endpoints)
from verify_hall_chains import all_tiny, random_cases, exhaustive


def witnesses(vertices, edges):
    if not vertices:
        yield ()
        return
    x = min(vertices)
    for i, (a, b, _) in enumerate(edges):
        if a == b or x not in (a, b) or a not in vertices or b not in vertices:
            continue
        for tail in witnesses(vertices-{a, b}, edges):
            yield (i,)+tail


def check(n, edges):
    table = list(witnesses(set(range(n)), edges)) if n <= 8 else []
    costs = sorted(exhaustive(n, edges))
    if n <= 8:
        assert costs == sorted({sum(edges[i][2] for i in m) for m in table})
    ans = spectrum(n, edges)
    assert sorted(ans) == costs, (n, edges, ans, costs)
    for r, m in ans.items():
        assert sorted(x for i in m for x in edges[i][:2]) == list(range(n))
        assert r == sum(edges[i][2] for i in m)
    checks = 0
    if len(costs) > 1 and n <= 8:
        h, color = certified_bound(n, edges)
        assert h > 0
        known = alternatives(table)
        for m in table:
            s = red_endpoints(edges, m)
            x = len(s)//2
            if x == costs[-1]:
                continue
            y, alt = successor(n, edges, m, h)
            assert y == costs[costs.index(x)+1], (edges, m, y, costs)
            assert tuple(sorted(alt)) in known
            assert len(red_endpoints(edges, alt) ^ s) <= 4*h*(2*h-1)
            checks += 1
    return checks


def alternatives(table):
    return {tuple(sorted(m)) for m in table}


def extras():
    rng = Random(930473)
    for n in [6, 8, 10]:
        for _ in range(45):
            pairs = list(combinations(range(n), 2))
            edges = [(x, y, rng.randrange(2)) for x, y in pairs if rng.random() < .37]
            edges += [(i, i+1, rng.randrange(2)) for i in range(0, n, 2)]
            yield n, edges, None
    # One complete color, or the complement of disjoint pairs, and arbitrary blue.
    for n in (6, 8, 10):
        for omit in (False, True):
            edges = [(i, j, 1) for i, j in combinations(range(n), 2)
                     if not omit or i//2 != j//2]
            edges += [(i, j, 0) for i, j in combinations(range(n), 2)
                      if rng.random() < .25 or i//2 == j//2]
            yield n, edges, None


def unsplittable():
    # For all red supports containing the fixed diagonal, up to six vertices,
    # compare with the direct definition via connectedness of every red PM+F.
    count = hits = 0
    for k in (1, 2, 3):
        n = 2*k
        e = tuple((i, i+1) for i in range(0, n, 2))
        other = sorted(set(combinations(range(n), 2))-set(e))
        for mask in range(1 << len(other)):
            edges = [(u, v, 1) for u, v in e] + [(u, v, 1)
                     for i, (u, v) in enumerate(other) if mask >> i & 1]
            red = {(u, v) for u, v, _ in edges}
            mats = list(witnesses(set(range(n)), edges))
            for f in _arrangements(e):
                bad = True
                for m in mats:
                    pairs = list(f)+[edges[i][:2] for i in m]
                    reach = {0}
                    for _ in range(n):
                        for a, b in pairs:
                            if a in reach or b in reach:
                                reach.update((a, b))
                    if len(reach) != n:
                        bad = False
                        break
                got = _cannot_split(f, red)
                assert bad == got, (edges, f, bad, got)
                count += 1
                hits += bad
    print("abstract pairs", count, "unsplittable", hits, flush=True)


if __name__ == "__main__":
    unsplittable()
    for group in (all_tiny, random_cases, extras):
        cases = steps = 0
        for n, edges, _ in group():
            steps += check(n, edges)
            cases += 1
        print(group.__name__, cases, "spectra", steps, "successors", flush=True)
