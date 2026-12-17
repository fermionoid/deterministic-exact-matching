"""Exact integer jets for a single color coefficient of the Pfaffian.

edges lists (u,v,red_bit,amplitude,tag), zero-based with u<v and
distinct nonnegative tags.  A returned nonzero jet certifies YES.
A zero list only certifies NO given an adequate a priori bound.
"""
from math import comb
from operator import index


def signed_moments(n, edges, target, order):
    n, target, order = map(index, (n, target, order))
    E = [tuple(map(index, edge)) for edge in edges]
    if not (n >= 0 and order >= 0 and
            all(0 <= i < j < n and c in (0, 1) and a and b >= 0
                for i, j, c, a, b in E) and
            len({e[-1] for e in E}) == len(E)):
        raise ValueError('invalid edge or repeated tag')
    zero = (0,) * (order + 1)
    if n % 2 or not 0 <= target <= n//2:
        return zero
    if target > n//4:
        return signed_moments(n, [(i, j, 1-c, a, b) for i, j, c, a, b in E],
                              n//2 - target, order)
    binom = [[comb(j, h) for h in range(j+1)] for j in range(order+1)]
    one = (1,) + zero[1:]
    # Elements of the ring Z[z]/(z^(target+1)) with integer derivatives at t=0.
    def add_product(acc, x, y, sign=1):
        for i, u in x.items():
            for j, v in y.items():
                if i+j > target:
                    continue
                w = acc.get(i+j, zero)
                r = tuple(w[k] + sign * sum(b * u[l] * v[k-l]
                          for l, b in enumerate(row) if u[l] and v[k-l])
                          for k, row in enumerate(binom))
                if any(r):
                    acc[i+j] = r
                else:
                    acc.pop(i+j, None)

    # S=J^{-1}K, J the direct sum of 2 by 2 skew blocks with Pfaffian one.
    S = [[] for _ in range(n)]
    for i, j, c, a, b in E:
        if c > target:
            continue
        for u, v, s in ((i, j, 1), (j, i, -1)):
            scale = (-1 if u % 2 else 1) * a * s
            S[u ^ 1].append((v, {c: tuple(scale << (b*l) for l in range(order+1))}))
    F = [{0: one}]
    traces = []
    P = [{i: {0: one}} for i in range(n)]
    for k in range(1, n//2 + 1):
        Q = [{} for _ in range(n)]
        for i, row in enumerate(S):
            for h, a in row:
                for j, b in P[h].items():
                    add_product(Q[i].setdefault(j, {}), a, b)
        P = Q
        tr = {}
        for i in range(n):
            for j, v in P[i].get(i, {}).items():
                tr[j] = tuple(a+b for a, b in zip(tr.get(j, zero), v))
        traces.append(tr)
        fk = {}
        for h, tr in enumerate(traces):
            add_product(fk, F[k-h-1], tr, (-1)**h)
        assert all(a % (2*k) == 0 for v in fk.values() for a in v)
        F.append({j: tuple(a//(2*k) for a in v) for j, v in fk.items()})
    return F[-1].get(target, zero)


def sidon_tags(n, colored_edges):
    """Vertex order 0,1,...,n-1 is the alternating spanning cycle."""
    n = index(n)
    colored_edges = (tuple(map(index, edge)) for edge in colored_edges)
    q = [(2*n*n+1)*i + i*i for i in range(1, n+1)]
    return [(i, j, c, 1 if j-i in (1, n-1) else 2, q[i]+q[j])
            for i, j, c in colored_edges]
