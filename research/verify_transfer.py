"""Finite independent checks of the terminal lemma in fixed-group.md.

Evaluate rational transfer matrices at integer points of a finite field.
Enumerate the signed path/cycle expansions separately. Check the existence
of the stated separators by brute force, without using numerical rank to
infer a symbolic lower bound for a separator.
"""

from itertools import combinations, product
from math import prod
from random import Random

P = 241
ROOT = 7
assert len({pow(ROOT, e, P) for e in range(P-1)}) == P-1


def rank_det(mat):
    rows = [[v % P for v in row] for row in mat]
    rank, det = 0, 1
    for j in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        if rank != pivot:
            rows[rank], rows[pivot] = rows[pivot], rows[rank]
            det = -det
        value = rows[rank][j]
        det = det*value % P
        inv = pow(value, -1, P)
        for i in range(rank+1, len(rows)):
            factor = rows[i][j]*inv % P
            rows[i] = [(a-factor*b) % P for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank, det if rank == len(rows) else 0


def transfer(n, size, arcs, chi):
    # Vertices are internal first, followed by sources and then sinks.
    a = [[int(i == j and i < n) for j in range(n+size)] for i in range(n+size)]
    for i, j, g, weight in arcs:
        a[i][j] = (a[i][j]+(-1 if i < n else 1)*chi[g]*weight) % P
    # Schur complement by Gaussian elimination.
    det = 1
    for j in range(n):
        i = next((k for k in range(j, n) if a[k][j]), None)
        if i is None:
            return None
        if i != j:
            a[j], a[i] = a[i], a[j]
            det *= -1
        det = det*a[j][j] % P
        inv = pow(a[j][j], -1, P)
        for i in range(j+1, n+size):
            f = a[i][j]*inv % P
            a[i] = [(x-f*y) % P for x, y in zip(a[i], a[j])]
    return det, [row[n:] for row in a[n:]]


def signed_terms(n, arcs, sources, sinks, orders):
    # A dormant vertex selects its identity entry (weight one).
    zero = (0,)*len(orders)
    rows = list(range(n))+[n+i for i in sources]
    cols = list(range(n))+[n+j for j in sinks]
    choices = {i: [] for i in rows}
    for i in range(n):
        choices[i].append((i, zero, 1))
    for i, j, g, weight in arcs:
        if i in choices and j in cols:
            choices[i].append((j, g, -weight if i < n else weight))
    sums = {}

    def rec(k, left, label, value):
        if k == len(rows):
            sums[label] = (sums.get(label, 0)+value) % P
            return
        for j, g, z in choices[rows[k]]:
            if j in left:
                pos = left.index(j)
                rec(k+1, left[:pos]+left[pos+1:],
                    tuple((x+y) % m for x, y, m in zip(label, g, orders)),
                    value*z*(-1)**pos % P)
    rec(0, cols, zero, 1)
    return sums


def hits(n, size, arcs, chi, removed):
    # An input source and output sink with the same offset are distinct.
    reach = {(i, 1) for i in range(n, n+size) if i not in removed}
    queue = list(reach)
    for v, w in queue:
        if v >= n+size and w != 1:
            return False
        for i, j, g, _ in arcs:
            t = j if j < n else j+size
            pair = t, w*chi[g] % P
            if i == v and t not in removed and pair not in reach:
                queue.append(pair)
                reach.add(pair)
    return True


def examine(n, size, orders, arcs, rng):
    labels = list(product(*(range(m) for m in orders)))
    q = prod(orders)
    assert all((P-1) % m == 0 for m in orders)
    chis = [{g: pow(ROOT, sum(x*y*((P-1)//m) for x, y, m in zip(index, g, orders)), P)
             for g in labels} for index in labels]
    for _ in range(100):
        marked = [(*arc, rng.randrange(1, P)) for arc in arcs]
        vals = [transfer(n, size, marked, chi) for chi in chis]
        if all(vals):
            break
    else:
        raise AssertionError("No regular evaluation point.")
    feasible, count = set(), 0
    for k in range(min(size, q-1)+1):
        for start, end in product(combinations(range(size), k), repeat=2):
            terms = signed_terms(n, marked, start, end, orders)
            feasible.update(terms)
            for (den, matrix), chi in zip(vals, chis):
                minor = [[matrix[i][j] for j in end] for i in start]
                value = den*rank_det(minor)[1] % P
                assert value == sum(chi[g]*c for g, c in terms.items()) % P
                count += 1
    if len(feasible) < q:
        a = vals[0][1]
        assert any(rank_det([[x-y for x, y in zip(r, t)] for r, t in zip(a, b)])[0] < q-1
                   for _, b in vals[1:])
        # A separator can be padded to the promised size.
        bound = min(n+2*size, 2*(q-2))
        assert any(hits(n, size, marked, chi, set(rem)) for chi in chis[1:]
                   for rem in combinations(range(n+2*size), bound))
    return count, int(len(feasible) < q)


def main():
    rng = Random(140021)
    tests = minor_count = missing = 0
    for orders in ((2,), (3,), (4,), (2, 2), (5,), (2, 3)):
        labels = list(product(*(range(m) for m in orders)))
        for _ in range(60):
            n, size = rng.randrange(1, 5), min(len(labels), 4)
            density = rng.uniform(.12, .54)
            arcs = [(i, j, rng.choice(labels)) for i, j in product(range(n+size), repeat=2)
                    if rng.random() < density]
            if arcs:
                i, j, _ = rng.choice(arcs)
                arcs.append((i, j, rng.choice(labels)))
            c, h = examine(n, size, orders, arcs, rng)
            tests += 1
            minor_count += c
            missing += h
    print("Terminal networks / missing some target", tests, missing)
    print("Signed determinant checks over F_241", minor_count)


if __name__ == "__main__":
    main()
