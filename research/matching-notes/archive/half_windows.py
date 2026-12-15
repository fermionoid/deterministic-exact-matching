"""Two cyclic systems of length-m windows, n=2m+1. Standard library.
Input: second capacity order (first is natural), d, optional forbidden p.
The lower certificate is always attainable. Lack of a common extension
of this particular certificate has no bearing on the optimum.
"""
from operator import index


def original(capacity):
    capacity = tuple(map(index, capacity))
    n = len(capacity)
    if n < 3 or n % 2 == 0 or sorted(capacity) != list(range(n)):
        raise ValueError("expected a permutation of 0,...,2m")
    return tuple(capacity[(i * ((n+1)//2)) % n] for i in range(n))


def avoid_pairing(order, p):
    n = len(order)
    i = order.index(p)
    mate = [None] * n
    for j in range(1, n, 2):
        a, b = order[(i+j)%n], order[(i+j+1)%n]
        mate[a], mate[b] = b, a
    return mate


def certificate(pi, d, p=0):
    """Return Q, a, b with |Q|=2d-1 avoiding p, and a,b outside Q+p.
    Q+a meets all first capacities, Q+b meets all second capacities.
    """
    second = original(pi)
    n = len(second)
    d, p = index(d), index(p)
    if not (1 <= d < n//2 and 0 <= p < n):
        raise ValueError("expected 1<=d<m and 0<=p<=2m")
    A = avoid_pairing(original(range(n)), p)
    B = avoid_pairing(second, p)
    chosen = set()
    for start in range(n):
        if start == p or start in chosen:
            continue
        v = start
        while True:
            chosen.add(v)
            if len(chosen) == 2*d-1:
                return frozenset(chosen), A[v], B[start]
            chosen.add(A[v])
            v = B[A[v]]
            if v == start:
                break
    raise ArithmeticError("cycle decomposition incomplete")


def window_loads(capacity, Q):
    """Counts in successive m-windows in the given capacity order."""
    n = len(capacity)
    m = n // 2
    Q = frozenset(Q)
    hits = [int(v in Q) for v in capacity]
    count = sum(hits[:m])
    for i in range(n):
        yield count
        count += hits[(i+m) % n] - hits[i]


def completions(capacity, d, Q):
    """All one-point extensions of a (2d-1)-set, in one capacity order."""
    capacity = tuple(map(index,capacity))
    original(capacity)
    n = len(capacity)
    d, Q = index(d), frozenset(map(index,Q))
    if not (1 <= d < n//2 and len(Q) == 2*d-1 and Q <= set(capacity)):
        raise ValueError("invalid d or Q")
    blocks = [0] * (2*n+1)
    for i, b in enumerate(window_loads(capacity,Q)):
        if b > d:
            return frozenset()
        if b == d:
            blocks[i] += 1
            blocks[i+n//2] -= 1
    for i in range(1, 2*n):
        blocks[i] += blocks[i-1]
    return frozenset(v for i, v in enumerate(capacity)
                     if v not in Q and not (blocks[i] or blocks[i+n]))
