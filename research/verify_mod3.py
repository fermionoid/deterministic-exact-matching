"""Independent finite check of the two-valued lifting lemma in mod3.md.

For 4 or 5 rows the complement of a simple brace has maximum degree
at most two. List all its possible path and even-cycle components, keeping
the two sides distinct. For each support test EVERY possible mod-3 labeling
with values in {0,1}, up to row/column shifts and complement. Rational and
modular linear systems use different fields. No third-party packages needed.
"""
from fractions import Fraction
from itertools import permutations
from math import factorial
from mod3 import _potentials


def types(n):
    choices = []
    for length in range(1, 2*n+1):
        for start in range(1 + length % 2):
            a = (length+1-start)//2
            choices.append((a, length-a, False, start))
        if length % 2 == 0 and length >= 4:
            choices.append((length//2, length//2, True, 0))

    def build(left, right, pos, desc):
        if left == right == 0:
            yield desc
        for t in range(pos, len(choices)):
            a, b, _, _ = choices[t]
            if a <= left and b <= right:
                yield from build(left-a, right-b, t, desc+[choices[t]])
    yield from build(n, n, 0, [])


def support(n, desc):
    row, col = 0, 0
    edges = {(i, j) for i in range(n) for j in range(n)}
    for a, b, closed, first in desc:
        nodes = []
        for i in range(a+b):
            if (first+i) % 2 == 0:
                nodes.append((0, row))
                row += 1
            else:
                nodes.append((1, col))
                col += 1
        if closed:
            nodes.append(nodes[0])
        for x, y in zip(nodes, nodes[1:]):
            if x[0]:
                x, y = y, x
            edges.remove((x[1], y[1]))
    assert row == col == n
    return edges


def is_brace(n, edges):
    for s in range(1, 1 << n):
        if s.bit_count() <= n-2:
            if len({v for u, v in edges if s >> u & 1}) < s.bit_count()+2:
                return False
    return True


def number_labeled(n, desc):
    # Partition-preserving automorphisms of each path/cycle, and permutations
    # of equal connected components in the complement.
    aut = 1
    for part in desc:
        a, b, closed, _ = part
        if closed:
            aut *= a+b
        elif a+b >= 3 and a != b:
            aut *= 2
    for part in set(desc):
        aut *= factorial(desc.count(part))
    total = factorial(n)**2
    assert not total % aut
    return total//aut


def normalized_rows(n, edges):
    matchings = [p for p in permutations(range(n))
                 if all((i, j) in edges for i, j in enumerate(p))]
    # Gauge away a tree including the reference perfect matching.
    tree = set(enumerate(matchings[0]))
    inside = {0}
    inverse = {v: i for i, v in tree}
    while len(inside) < n:
        u, v = next((i, j) for i, j in sorted(edges)
                    if (i in inside) != (inverse[j] in inside))
        tree.add((u, v))
        inside.update([u, inverse[v]])
    free = sorted(edges - tree)
    rows = [tuple(int(p[i] == j) for i, j in free) for p in matchings]
    d = len(free)
    assert d == len(edges) - 2*n + 1 and not any(rows[0])
    return free, rows


def independent_mod3(rows):
    pivots = {}
    subset = []
    for row in rows:
        v = list(row)
        for i in sorted(pivots):
            if v[i]:
                v = [(x-v[i]*y) % 3 for x, y in zip(v, pivots[i])]
        if any(v):
            i = next(j for j, x in enumerate(v) if x)
            pivots[i] = [(x*v[i]) % 3 for x in v]
            subset.append(row)
    return subset


def inverse_rational(matrix):
    n = len(matrix)
    a = [list(map(Fraction, row))+[Fraction(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        i = next(i for i in range(j, n) if a[i][j])
        a[j], a[i] = a[i], a[j]
        a[j] = [v/a[j][j] for v in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [v-a[i][j]*z for v, z in zip(a[i], a[j])]
    return [row[n:] for row in a]


def check_support(n, edges, expect_exception=False):
    free, rows = normalized_rows(n, edges)
    basis = independent_mod3(rows)
    d = len(free)
    assert len(basis) == d
    inverse = inverse_rational(basis)
    mod = [[int(t.numerator * pow(t.denominator, -1, 3)) % 3 for t in a]
           for a in inverse]
    # Every matching's label as a linear combination of the basis labels.
    comb = {tuple(sum(a[i]*mod[i][j] for i in range(d)) % 3 for j in range(d))
            for a in rows}
    constraints = []
    for a in comb:
        if a.count(1) + a.count(2) == 0:
            continue
        masks = tuple(sum(1 << j for j, t in enumerate(a) if t == val)
                      for val in (1, 2))
        constraints.append(masks)
    constraints.sort(key=lambda ab: (ab[0] | ab[1]).bit_count())
    valid = exceptional = 0
    for mask in range(1 << d):
        if any(((mask & u).bit_count()-(mask & v).bit_count()) % 3 == 2
               for u, v in constraints):
            continue
        valid += 1
        selected = [i for i in range(d) if mask >> i & 1]
        z = [sum(a[i] for i in selected) % 3 for a in mod]
        w = [sum(a[i] for i in selected) for a in inverse]
        labels = [sum(x*y for x, y in zip(r, z)) % 3 for r in rows]
        assert set(labels) <= {0, 1}
        int_lift = [sum(y for x, y in zip(r, w) if x) for r in rows]
        if labels != int_lift:
            exceptional += 1
        if not expect_exception:
            g = {e: 1 for e in edges}
            g.update({e: 1 << v for e, v in zip(free, z)})
            assert any(_potentials(n, g, {i}) is not None for i in range(2*n))
    assert bool(exceptional) == expect_exception
    return d, valid, exceptional


def run(n):
    examples = labeled = assignments = valid = 0
    for desc in types(n):
        edges = support(n, desc)
        if not is_brace(n, edges):
            continue
        multiplicity = number_labeled(n, desc)
        d, good, _ = check_support(n, edges)
        examples += 1
        labeled += multiplicity
        assignments += multiplicity * 3**d
        valid += multiplicity * good
    print(f"n={n}: {examples} support types, {labeled} labeled braces, "
          f"{assignments} normalized assignments covered, "
          f"{valid} two-valued cases (including constants), zero exceptions")
    return examples, labeled, assignments, valid


if __name__ == "__main__":
    e = {(i, j) for i in range(3) for j in range(3)}
    print("n=3: K33 (dimension, two-valued or constant, exceptions)",
          check_support(3, e, True))
    assert run(4)[:2] == (5, 209)
    run(5)
