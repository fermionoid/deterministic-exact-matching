"""Reproducible finite checks for mod4.md. No part of the proof needs this search."""
from collections import Counter
from itertools import combinations, permutations, product
import mod4


def exhaustive():
    counts = Counter()
    off = [(i, j) for i, j in product(range(3), repeat=2) if i != j]
    for vals in product((None, 0, 1, 2, 3), repeat=6):
        labels = dict(zip(off, vals))
        labels.update({(i, i): 0 for i in range(3)})
        data = [(a, b, w) for (a, b), w in labels.items() if w is not None]
        possible = set()
        for perm in permutations(range(3)):
            weights = [labels[e] for e in enumerate(perm)]
            if None not in weights:
                possible.add(sum(weights) % 4)
        assert mod4.residues(3, data) == possible
        adj = mod4._contract(3, data, [(i, i, 0) for i in range(3)])
        assert mod4._gain_two(adj) == (2 in possible)
        # Test all possible boundary sets without using the disjoint-cycle shortcut.
        for size in range(4):
            boundary = False
            for choice in combinations(range(3), size):
                rem = set(choice)
                part = mod4._analyze(adj, rem)
                if part is None:
                    continue
                boundary = True
                assert (part is True or mod4._block_dp(adj, rem, *part)) == (2 in possible)
            if boundary and 2 not in possible:
                counts[size] += 1
                break
        if 2 in possible:
            counts["yes"] += 1
    assert sum(counts.values()) == 5**6
    print("3 rows with reference diagonal, 5^6 cases. Gain 2 or min transversal size:", counts)


def routes():
    """Check the six possible first-contact orders against all six last-contact orders."""
    # Five rails 0 < i=1 < 2 < j=3 < 4. Each relevant comparison is on a triple.
    for first, last in product(permutations("abc"), repeat=2):
        def earlier(x, y, ordering):
            u, v, w = sorted(set(x+y))
            key = {(u, v): "a", (u, w): "b", (v, w): "c"}
            return ordering.index(key[tuple(sorted(x))]) < ordering.index(key[tuple(sorted(y))])

        def leave(k):
            return earlier((1, k), (1, 3), first)

        def arrive(k, q):
            return earlier((1, 3), (k, q), last)

        if any(leave(k) and arrive(k, q) for k in (0, 2, 4) for q in (1, 3)):
            continue
        k, h, q = {"cab": (2, 0, 3), "cba": (4, 0, 1), "bca": (4, 2, 1)}["".join(first)]
        assert leave(k) and arrive(h, q)
        assert earlier((1, k), (k, h), first)
        assert earlier((k, h), (h, q), first)
    print("36 first/last patterns, all bypass routes verified")


def separators():
    """Necessary implications on a homogeneous set of five rails."""
    universe = range(5)
    for x, y in combinations(range(4), 2):
        selected = {}
        for quartet in combinations(universe, 4):
            selected[frozenset(quartet)] = {quartet[x], quartet[y]}

        def sep(rail, p, a, b):
            return selected[frozenset((rail, p, a, b))] == {rail, p}

        # If p separates a,q, then a and p occur in the same q-gap.
        assert any(sep(t, p, a, q) and sep(t, q, a, b) != sep(t, q, p, b)
                   for t, p, a, q, b in permutations(universe))
    print("6 homogeneous single-separator patterns, all violate the gap rule")


if __name__ == "__main__":
    routes()
    separators()
    exhaustive()
