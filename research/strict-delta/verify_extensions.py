"""Small exact checks for the non-strict and optimization notes.

Use Python 3.10+ without -O. No third-party dependencies.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def sgn(a):
    return (a > 0)-(a < 0)


def check_regular(A, stats):
    # A rank-two row matroid is binary precisely when, after simplification,
    # it has at most three different nonzero directions.
    directions = {(x//gcd(x, y)*sgn(x or y), y//gcd(x, y)*sgn(x or y)) for x, y in A}
    D = {abs(det(a, b)) for a, b in combinations(A, 2)}-{0}
    if not D:
        return
    stats['matrices'] += 1
    P = {x*y for x in D for y in D}
    if not any(x+y in P for x in P for y in P):
        stats['sum_free_product_set'] += 1
        assert len(directions) <= 3
    if len(directions) > 3:
        stats['nonregular'] += 1
        return
    g = gcd(*D)
    stats['regular'] += 1
    stats['gcd_one_without_unit_basis'] += int(g == 1 and 1 not in D)
    for a, b in combinations(A, 2):
        delta = det(a, b)
        if not delta:
            continue
        stats['row_bases'] += 1
        # Scaled normalized matrix T times signed det(B).
        T = [(det(z, b), det(a, z)) for z in A]
        unit = [(sgn(x), sgn(y)) for x, y in T]
        assert all(abs(det(x, y)) <= 1 for x, y in combinations(unit, 2))
        # Fix the scales of basis elements with the first at |det B|.
        # For a row using both coordinates their scale ratio is determined.
        ratios = {(abs(x)//gcd(x, y), abs(y)//gcd(x, y)) for x, y in T if x and y}
        assert len(ratios) <= 1
        p, q = next(iter(ratios), (1, 1))
        scales = (q*abs(delta), p*abs(delta))
        rows = []
        for x, y in T:
            s = q*abs(x) or p*abs(y)
            assert not x or s == q*abs(x)
            assert not y or s == p*abs(y)
            rows.append(s)
        # Check the log variation identity by cross-multiplying products.
        weights = [rows[i]*rows[j] for i, j in combinations(range(len(A)), 2)
                   if det(A[i], A[j])]
        assert max(weights)*min(D) == min(weights)*max(D)
        # On each basis coordinate, off-diagonal contributions are known once
        # the corresponding sign row in that coordinate class is fixed.
        diag = [(x if rows[i] == scales[0] else 0,
                 y if rows[i] == scales[1] else 0) for i, (x, y) in enumerate(T)]
        assert all(x in (0, delta, -delta) and y in (0, delta, -delta) for x, y in diag)
        for y0, y1 in product(range(-2, 3), repeat=2):
            stats['basis_points'] += 1
            num = [x*y0+y*y1 for x, y in T]
            shift = [z-x*y0-y*y1 for (x, y), z in zip(diag, num)]
            assert all(z % delta == 0 for z in num) == all(z % delta == 0 for z in shift)
            if any(z % delta for z in shift):
                continue
            stats['integral_outputs'] += 1
            o = [z//delta for z in num]
            # Independent lattice test. Appending o as a new column leaves
            # the column lattice unchanged exactly if its index is unchanged.
            enlarged = g
            for i, j in combinations(range(len(A)), 2):
                for k in range(2):
                    enlarged = gcd(enlarged, A[i][k]*o[j]-A[j][k]*o[i])
            xnum = (b[1]*y0-a[1]*y1, a[0]*y1-b[0]*y0)
            assert (enlarged == g) == all(z % delta == 0 for z in xnum)
            stats['rejected_by_index'] += int(enlarged != g)
            if g == 1:
                assert enlarged == g


def counterexample(n):
    # Encode x_i and -y_j as Boolean bits. Removing a slack or variable
    # as a possible change pins the indicated bits to zero.
    pins = [1 << i for i in range(2*n)]
    pins += [(1 << i) | (1 << (n+j)) for i in range(n) for j in range(n)]
    allowed = []
    for mask in range(1 << (2*n)):
        x = (mask & ((1 << n)-1)).bit_count()
        y = (mask >> n).bit_count()
        if not x or not y:
            allowed.append((mask, (2*x+3*y) % 6))
    assert {a for _, a in allowed} == {0, 2, 3, 4}
    tested = 0
    for k in range(n):
        for subset in combinations(pins, k):
            touched = 0
            for p in subset:
                touched |= p
            assert gcd(6, *(a for mask, a in allowed if not mask & touched)) == 1
            tested += 1
    assert gcd(6, *(a for mask, a in allowed if not mask & ((1 << n)-1))) > 1
    return tested


if __name__ == '__main__':
    candidates = [(a,b) for a,b in product(range(3), range(-2,3)) if a or b > 0]
    stats = Counter()
    for A in combinations(candidates, 4):
        check_regular(A, stats)
    check_regular(((2,0),(0,3),(5,5)), stats)
    # Odd scales make every nonzero basis determinant odd. In the second
    # family the two nonzero magnitudes are 2 and 3.
    for x, y in product((1,3,5,7), repeat=2):
        check_regular(((1,0),(0,x),(y,y),(x,0)), stats)
    check_regular(((2,0),(3,0),(0,1),(0,-1)), stats)
    assert stats['sum_free_product_set'] > 0
    print(dict(stats))
    print('pin sets below the required size:', [counterexample(n) for n in range(2,5)])
