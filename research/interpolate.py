"""An all-integer alternative to permutation expansion for the affine test.

Given a square array of B, R and dot entries, count target matchings by a
subset recurrence. Recover the determinant coefficient as a polynomial in
the row shift using fraction-free elimination and two Newton interpolations.
Only Python 3.10+ standard library modules are used.
"""
from functools import cache
import json
from math import factorial
from pathlib import Path


def validate(rows, target):
    if not isinstance(rows, (list, tuple)):
        raise ValueError("Expected a list or tuple of strings")
    n = len(rows)
    if not all(isinstance(r, str) and len(r) == n and set(r) <= set(".BR")
               for r in rows):
        raise ValueError("Expected a square array over .BR")
    if type(target) is not int or not 0 <= target <= n:
        raise ValueError("Target must be between 0 and n")


def count_and_witness(rows, target):
    """Keep the remaining columns in a bit set and process rows in order."""
    validate(rows, target)
    n = len(rows)

    @cache
    def fill(mask, need):
        left = mask.bit_count()
        if need < 0 or need > left:
            return 0, None
        if not left:
            return 1, ()
        ways, first = 0, None
        row = rows[n-left]
        for j, mark in enumerate(row):
            if mark != "." and mask & (1 << j):
                count, tail = fill(mask ^ (1 << j), need - (mark == "R"))
                ways += count
                if count and first is None:
                    first = (j,) + tail
        return ways, first

    return fill((1 << n)-1, target)


def determinant(matrix):
    """Bareiss elimination with a row swap if the pivot is zero."""
    a = [list(row) for row in matrix]
    n = len(a)
    if not n:
        return 1
    sign = prev = 1
    for k in range(n-1):
        if not a[k][k]:
            p = next((i for i in range(k+1, n) if a[i][k]), None)
            if p is None:
                return 0
            a[k], a[p] = a[p], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                numerator = pivot*a[i][j] - a[i][k]*a[k][j]
                a[i][j], rest = divmod(numerator, prev)
                if rest:
                    raise ArithmeticError("Nonexact Bareiss division")
            a[i][k] = 0
        prev = pivot
    return sign*a[-1][-1]


def coefficients(samples):
    """Recover a polynomial in Z[t] of degree < len(samples) at 0,1,..."""
    diffs = list(samples)
    poly = [0] * len(diffs)
    basis = [1]
    for order in range(len(samples)):
        multiple, rest = divmod(diffs[0], factorial(order))
        if rest:
            raise ArithmeticError("Interpolant has noninteger coefficients")
        for j, value in enumerate(basis):
            poly[j] += multiple*value
        # The next falling factorial is (t - order) times the current one.
        basis = [a - order*b for a, b in zip([0]+basis, basis+[0])]
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
    return poly


def polynomial(rows, target):
    """Return all coefficients, constant term first, including trailing zeros."""
    validate(rows, target)
    n = len(rows)
    samples = []
    for t in range(n*(n-1)//2 + 1):
        at_t = []
        for x in range(n+1):
            a = [[(t+i)**j * (x if mark == "R" else int(mark == "B"))
                  for j, mark in enumerate(row)] for i, row in enumerate(rows)]
            at_t.append(determinant(a))
        samples.append(coefficients(at_t)[target])
    return coefficients(samples)


def check_file(path):
    original = json.loads(path.read_text(encoding="utf-8"))
    rows, target = original["rows"], original["red_target"]
    validate(rows, target)
    if len(rows) < 2:
        raise ValueError("The row-swap control requires at least two rows")
    for name, graph in [("original", rows), ("swapped", [rows[1], rows[0], *rows[2:]])]:
        count, witness = count_and_witness(graph, target)
        poly = polynomial(graph, target)
        yield {"case": name, "count": count, "witness": witness,
               "zero": not any(poly), "at_t_1": sum(poly), "coefficients": poly}


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    for record in check_file(args.input):
        print(json.dumps(record))
