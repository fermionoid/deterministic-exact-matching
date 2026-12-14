"""Generate affine determinant counterexamples as B/R/dot arrays.

Each n >= 7 and 0 < target < n has a brace with 8*(n-7)! target
matchings. The optional variant has growing Hall slack, for n >= 11.
"""
import json


CORE = (
    ".R..BB.",
    "BRR....",
    "B..B.B.",
    "BB.R...",
    "..BBRBR",
    "B....BB",
    "..BRRRR",
)
A = (0, 2, 4, 5, 6)
B = (1, 3)


def _complement(rows, flip):
    if not flip:
        return tuple(rows)
    table = str.maketrans("BR", "RB")
    return tuple(row.translate(table) for row in rows)


def _require(n, target, minimum):
    if (type(n) is not int or n < minimum or type(target) is not int
            or not 1 <= target < n):
        raise ValueError(f"Expected integers n >= {minimum} and 1 <= target < n")


def family(n, target):
    """The base construction. Indices start at zero."""
    _require(n, target, 7)
    m = min(target, n-target)
    size = n-7
    rows = [row + ("R" if i in (0, 3) else ".") * size
            for i, row in enumerate(CORE)]
    rows.extend(["B.B...." + "B" * size] * size)
    # Each of these all-blue rows can independently add one to every count.
    for i in [2, 5, *range(7, n)][:m-1]:
        rows[i] = rows[i].replace("B", "R")
    return _complement(rows, m != target)


def sizes(n):
    """Block sizes for the high-expansion variant."""
    if type(n) is not int or n < 11:
        raise ValueError("Expected an integer n >= 11")
    d = (n-1)//4
    a = max(5, d)
    return a, d, n-a-d


def expanded(n, target):
    """Hall expansion at least min(n, |S| + floor((n-1)/4)) for nonempty S."""
    _require(n, target, 11)
    m = min(target, n-target)
    a, _, w = sizes(n)
    last = n-w
    u_rows = A + tuple(range(7, a+2))
    u_cols = tuple(range(2, a+2))
    v_rows = B + tuple(range(a+2, last))
    v_cols = (0, 1) + tuple(range(a+2, last))
    tail = tuple(range(last, n))
    g = [["."] * n for _ in range(n)]

    for i in A:
        g[i][2:7] = CORE[i][2:]
    for i in B:
        g[i][:2] = CORE[i][:2]
    for i in range(7, last):
        g[i][i] = "B"
    for i in tail:
        g[i][last:] = ("R" if i-last < m-1 else "B") * w

    for rows, cols in [(u_rows, v_cols), (v_rows, tail), (tail, u_cols)]:
        for i in rows:
            for j in cols:
                g[i][j] = "R"
    return _complement(("".join(row) for row in g), m != target)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("target", type=int)
    parser.add_argument("--expanded", action="store_true")
    args = parser.parse_args()
    make = expanded if args.expanded else family
    try:
        data = make(args.n, args.target)
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps({"red_target": args.target, "rows": data}, indent=2))
