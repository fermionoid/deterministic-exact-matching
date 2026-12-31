"""Independent checks for mod_three.py. Run with python3 -B verify_mod_three.py."""
from collections import Counter
from itertools import permutations, product
from random import Random

from mod_three import find_matching, residues


def brute(n, edges):
    """Enumerate by the smallest uncovered vertex, including parallel edges."""
    def visit(remaining, weight):
        if not remaining:
            yield weight % 3
            return
        u = min(remaining)
        for x, y, w in edges:
            if u in (x, y) and x in remaining and y in remaining:
                yield from visit(remaining - {x, y}, weight + w)

    return set(visit(set(range(n)), 0))


def check(n, edges, expected=None):
    if expected is None:
        expected = brute(n, edges)
    found = residues(n, edges)
    assert found == expected, (n, edges, expected, found)
    for r in (-3, 1, 8):
        witness = find_matching(n, edges, r)
        if r % 3 not in expected:
            assert witness is None, (n, edges, r, witness)
            continue
        assert witness is not None and all(0 <= i < len(edges) for i in witness)
        assert sorted(v for i in witness for v in edges[i][:2]) == list(range(n))
        assert sum(edges[i][2] for i in witness) % 3 == r % 3
    return len(found)


def exhaustive(k):
    assignments = [tuple(i*k + j for i, j in enumerate(perm))
                   for perm in permutations(range(k))]
    counts = Counter()
    for matrix in product((None, 0, 1, 2), repeat=k*k):
        expected = {sum(matrix[i] for i in p) % 3 for p in assignments
                    if all(matrix[i] is not None for i in p)}
        edges = [(i//k, k+i%k, w) for i, w in enumerate(matrix) if w is not None]
        actual = residues(2*k, edges)
        assert expected == actual, (matrix, expected, actual)
        counts[len(actual)] += 1
    print("exhaustive", k, "x", k, "graphs", sum(counts.values()),
          "by number of residues", sorted(counts.items()))


def controls():
    check(0, [])
    check(5, [(0, 1, 1), (2, 3, 1)])
    check(4, [(0, 1, 2), (0, 2, 1), (0, 3, 0)])
    check(2, [(1, 0, -12), (0, 1, 4), (1, 0, 2), (1, 0, 2)])
    check(6, [(0, 1, 1), (2, 3, -4), (4, 5, 5), (0, 3, 1), (2, 5, 1)])
    for n, edges in [(2, [(0, 2, 0)]), (1, [(0, 0, 0)]),
                     (3, [(0, 1, 1), (1, 2, 1), (2, 0, 1)])]:
        try:
            residues(n, edges)
        except ValueError:
            continue
        raise AssertionError((n, edges))

    # The three cyclic permutations and the three anticyclic permutations
    # both sum to the all-ones matrix. Their signed residues differ, ruling
    # out a real affine lift even though the quadratic test rejects 0.
    edges = [(i, 3+j, i*j) for i, j in product(range(3), repeat=2)]
    for slope, value in [(1, 2), (-1, 1)]:
        triples = [[3*i + (slope*i + b) % 3 for i in range(3)] for b in range(3)]
        assert sorted(sum(triples, [])) == list(range(9))
        assert all(sum(edges[i][2] for i in p) % 3 == value for p in triples)
    check(6, edges, {1, 2})
    # An arbitrary target can be the missing class.
    for shift in (1, 2):
        check(6, [(u, v, w+shift*(u == 1)) for u, v, w in edges],
              {(shift+1) % 3, (shift+2) % 3})

    # Every matching has the same unperturbed weight on this dense graph.
    k = 10
    dense = [(i, k+j, 7*i - 4*j) for i, j in product(range(k), repeat=2)]
    check(2*k, dense, {0})
    dense[0] = (0, k, 1)
    check(2*k, dense, {0, 1})
    print("controls passed, including K3,3 without a real affine lift and dense K10,10")


def random_checks():
    rng = Random(12032026)
    counts = Counter()
    for k in range(1, 8):
        for trial in range(60):
            labels = list(range(2*k))
            rng.shuffle(labels)
            edges = []
            for i, j in product(range(k), repeat=2):
                if (i != j or trial % 3 == 0) and rng.randrange(3):
                    continue
                u, v = labels[i], labels[k+j]
                for _ in range(1 + int(rng.randrange(7) == 0)):
                    if rng.randrange(2):
                        u, v = v, u
                    edges.append((u, v, rng.randrange(-100, 101)))
            rng.shuffle(edges)
            counts[check(2*k, edges)] += 1
    print("random multigraphs", sum(counts.values()), "all witnesses checked",
          "by number of residues", sorted(counts.items()))


if __name__ == "__main__":
    controls()
    random_checks()
    for size in (1, 2, 3):
        exhaustive(size)
