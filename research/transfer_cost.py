"""A numerical rank certificate for layered.md, including nonbipartite graphs.

The prime is fixed. Supply one field value per input edge. A rank above
the bound proves existence. A smaller rank does not decide the instance.
No third-party packages required.
"""

PRIME = 1_000_003


class Singular(ValueError):
    """The constant mandatory block is singular at this evaluation."""


def eliminate(a):
    """Rank by modular elimination. If square and invertible, also return inverse."""
    n, m = len(a), len(a[0]) if a else 0
    a = [[x % PRIME for x in row]+[int(i == j) for j in range(n)] for i, row in enumerate(a)]
    r = 0
    for j in range(m):
        k = next((k for k in range(r, n) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        c = pow(a[r][j], -1, PRIME)
        a[r] = [(x*c) % PRIME for x in a[r]]
        for i in range(n):
            if i != r and a[i][j]:
                c = a[i][j]
                a[i] = [(x-c*y) % PRIME for x, y in zip(a[i], a[r])]
        r += 1
    return r, ([row[m:] for row in a] if r == n == m else None)


def minus_product(dst, a, b):
    for i, row in enumerate(a):
        for h, x in enumerate(row):
            if x:
                for j, y in enumerate(b[h]):
                    dst[i][j] = (dst[i][j]-x*y) % PRIME


def coefficient(n, s, t, edges, d, values, *, bipartite=False):
    """Return the d-th coefficient of the S by T Schur complement.

    General graph numbering: 0..n-1 mandatory, next s in S, next t in T.
    Edges within S or within T are immaterial. Bipartite numbering is
    the same as in layered.py, with n mandatory rows AND n mandatory
    columns. Parallel edges are kept distinct.
    """
    if any(not isinstance(k, int) or k < 0 for k in (n, s, t, d)):
        raise ValueError("nonnegative integer sizes and horizon required")
    edges, values = list(edges), list(values)
    if len(edges) != len(values):
        raise ValueError("one evaluation per edge")
    mat = [[[0]*(n+t) for _ in range(n+s)] for _ in range(d+1)]
    for (u, v, w), x in zip(edges, values):
        if any(not isinstance(a, int) for a in (u, v, w, x)) or min(u, v, w) < 0:
            raise ValueError("invalid edge or evaluation")
        if bipartite:
            if u >= n+s or v >= n+t:
                raise ValueError("edge outside the graph")
            arcs = [(u, v, x)]
        else:
            if u == v or max(u, v) >= n+s+t:
                raise ValueError("loop or edge outside the graph")
            a, b = sorted((u, v))
            arcs = [(a, b, x), (b, a, -x)]
        if w > d:
            continue
        for a, b, val in arcs:
            if not bipartite:
                if a >= n+s or n <= b < n+s:
                    continue
                if b >= n+s:
                    b -= s
            mat[w][a][b] = (mat[w][a][b]+val) % PRIME
    A = [[row[:n] for row in m[:n]] for m in mat]
    _, inv = eliminate(A[0])
    if inv is None:
        raise Singular("singular zero-cost block")
    # Compute X(z) = A(z)^{-1} C(z) by ascending degrees.
    solved = []
    for i in range(d+1):
        rhs = [row[n:] for row in mat[i][:n]]
        for j in range(1, i+1):
            minus_product(rhs, A[j], solved[i-j])
        x = [[0]*t for _ in range(n)]
        minus_product(x, inv, rhs)
        solved.append([[(-a) % PRIME for a in row] for row in x])
    ans = [row[n:] for row in mat[d][n:]]
    for i in range(d+1):
        minus_product(ans, [row[:n] for row in mat[i][n:]], solved[d-i])
    return ans


def evaluate(n, s, t, edges, d, values, *, bipartite=False):
    """Return rank, upper bound on a NO instance, and a positive certificate bit."""
    data = coefficient(n, s, t, edges, d, values, bipartite=bipartite)
    rank = eliminate(data)[0]
    bound = (1 if bipartite else 2)*d*d
    return rank, bound, rank > bound
