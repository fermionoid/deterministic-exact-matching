"""Optional second computation for the 8-vertex table in solid.md.

Requires SymPy. Shares the input graph generator with verify_solid.py.
Uses independent code for the fractional obstruction, PMs, adjacent pairs,
quadratic and triple relations, and the integer invariant factors.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import prod

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from solid import edge_list, layers


def pairings(vertices):
    if not vertices:
        yield frozenset()
        return
    a = min(vertices)
    for b in sorted(vertices - {a}):
        for m in pairings(vertices - {a, b}):
            yield m | {(a, b)}


def cycle(vertices):
    return frozenset(tuple(sorted(e)) for e in zip(vertices, vertices[1:] + vertices[:1]))


def forbidden_eight():
    """The only two possibilities are 3+5 and 3+3+2."""
    used = set()
    for t in combinations(range(8), 3):
        others = sorted(set(range(8)) - set(t))
        for path in permutations(others):
            used.add(cycle(t) | cycle(path))
            used.add(cycle(t) | cycle(path[:3]) | cycle(path[3:]))
    return used


def one_cycle(first, second):
    edges = first ^ second
    if not edges:
        return False
    reached = set(next(iter(edges)))
    prev = None
    while reached != prev:
        prev = set(reached)
        for u, v in edges:
            if u in reached or v in reached:
                reached.update((u, v))
    return all(u in reached for u, _ in edges)


def constraints(pm, degree):
    groups = defaultdict(list)
    for choice in combinations(range(len(pm)), degree):
        # Every decomposition in a bucket uses the identical edge multiset.
        groups[tuple(sorted(e for i in choice for e in pm[i]))].append(choice)
    out = []
    for group in groups.values():
        for a, b in combinations(group, 2):
            if degree == 3 and not all(one_cycle(pm[i], pm[j])
                                       for i, j in combinations(a + b, 2)):
                continue
            out.append([int(i in a) - int(i in b) for i in range(len(pm))])
    return out


def invariants(matrix):
    if not matrix:
        return 0, 1
    diag = smith_normal_form(Matrix(matrix), domain=ZZ)
    values = [abs(int(v)) for v in diag.diagonal() if v]
    return len(values), prod(values)


def check():
    pm8 = tuple(pairings(set(range(8))))
    bad = forbidden_eight()
    assert len(pm8) == 105 and len(bad) == 952
    classes = Counter()
    for graph in list(layers(8))[-1]:
        edges = set(edge_list(graph))
        pm = [m for m in pm8 if m <= edges]
        if not pm or any(f <= edges for f in bad):
            continue
        classes["BvN"] += 1
        incidence = [[1] + [int(e in m) for e in sorted(edges)] for m in pm]
        nullity = len(pm) - invariants(incidence)[0]
        if not nullity:
            continue
        classes["nonzero"] += 1
        pairs = constraints(pm, 2)
        rank, index = invariants(pairs)
        if rank < nullity:
            classes["rank gap"] += 1
        elif index > 1:
            classes[f"index {index}"] += 1
        else:
            continue
        assert invariants(pairs + constraints(pm, 3)) == (nullity, 1)
    assert classes == {"BvN": 4649, "nonzero": 1127, "rank gap": 467, "index 2": 31}
    print("Independent Smith computation", dict(classes))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions to run this check.")
    check()
