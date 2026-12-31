"""Small-instance pinning oracle. Python 3.11+, no external packages.

Edges have distinct IDs, including parallel edges.  All tests use exact
enumeration.  The two computations below share the list of matchings.
"""

from collections import Counter
from itertools import combinations, product


def matchings(vertices, edges):
    if not vertices:
        yield frozenset()
        return
    v = min(vertices)
    for i, endpoints in enumerate(edges):
        if v in endpoints and endpoints <= vertices:
            for rest in matchings(vertices - endpoints, edges):
                yield rest | {i}


def single_flips(base, alternatives):
    """An alternative differing on one connected component is one cycle flip."""
    result = []
    for i, candidate in enumerate(alternatives):
        row = []
        for j, other in enumerate(alternatives):
            if i == j:
                continue
            changed = candidate ^ other
            stack = [next(iter(changed))]
            unseen = set(changed)
            while stack:
                e = stack.pop()
                if e in unseen:
                    unseen.remove(e)
                    stack.extend(f for f in unseen if base[f] & base[e])
            if not unseen:
                row.append((j, candidate - other))
        result.append(row)
    return result


def subsets(matching):
    for k in range(len(matching) + 1):
        for pins in combinations(sorted(matching), k):
            yield frozenset(pins)


def check(n, edges, inputs, q):
    edges = [frozenset(e) for e in edges]
    pm = list(matchings(frozenset(range(n)), edges))
    flips = single_flips(edges, pm)
    cases = Counter()
    for weights in inputs:
        assert len(weights) == len(edges)
        residues = [sum(weights[e] for e in m) % q for m in pm]
        if not pm:
            cases["empty"] += 1
            continue
        if len(set(residues)) == q:
            cases["full"] += 1
            continue
        minima = []
        for i, m in enumerate(pm):
            others = [t for j, t in enumerate(pm) if residues[j] != residues[i]]
            cycles = [s for j, s in flips[i] if residues[j] != residues[i]]
            direct = next(p for p in subsets(m) if all(not p <= t for t in others))
            cover = next(p for p in subsets(m) if all(p & c for c in cycles))
            assert direct == cover
            minima.append(len(direct))
        # Distinguish "some reference" from "every reference".
        cases[(min(minima), max(minima))] += 1
    return cases


def main():
    # Six potential edges, each absent or labeled 0,1,2.
    complete = list(combinations(range(4), 2))
    four = Counter()
    for code in product(range(-1, 3), repeat=6):
        present = [(e, w) for e, w in zip(complete, code) if w >= 0]
        four.update(check(4, [e for e, _ in present], [[w for _, w in present]], 3))
    assert four == {"empty": 343, (0, 0): 1971, (1, 1): 1620, "full": 162}
    print("Four vertices, q=3", dict(four))

    # A vertex-potential shift changes all perfect matching weights equally.
    # Clear the five star edges 0i and edge 12.  The six equations for the
    # six potentials have a unique solution because 2 is a unit modulo 3.
    fixed = [(0, i) for i in range(1, 6)] + [(1, 2)]
    rest = [e for e in combinations(range(6), 2) if e not in fixed]
    inputs = ((0,) * 6 + x for x in product(range(3), repeat=len(rest)))
    six = check(6, fixed + rest, inputs, 3)
    assert six == {(0, 0): 1, (1, 1): 150, "full": 19482, (1, 2): 20, (2, 2): 30}
    triangle = [int(u >= 3) for u, v in fixed + rest]
    assert check(6, fixed + rest, [triangle], 3) == {(1, 2): 1}
    print("Complete K6, normalized, q=3", dict(six))

    # The single-pin obstruction in the repository's two-pins.md.
    edges = [(i, 3 + j) for i, j in product(range(3), repeat=2)]
    w = [int((v - u) % 3 == 1) for u, v in edges]
    assert check(6, edges, [w], 3) == {(2, 2): 1}
    print("K3,3, q=3, minimum pin count at every reference: 2")

    # Each component has two parallel edges, with labels 0 and 1.
    # Every component must be pinned, up to q-2 components.
    for q in (3, 5, 7):
        m = q - 2
        edges = [(2 * i, 2 * i + 1) for i in range(m) for _ in range(2)]
        assert check(2 * m, edges, [[0, 1] * m], q) == {(m, m): 1}
        print("Parallel pairs, prime", q, "minimum pins", m)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without -O")
    main()
