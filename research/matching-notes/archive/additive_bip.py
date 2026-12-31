"""Deterministic one-sided additive approximation to an entire PM spectrum.

Rows and columns both use 0..n-1. Parallel edges keep original IDs. gap is
a positive integer. Two consecutive samples farther than gap apart never
hide a true value, and both extremes are included. gap=1 gives all values.
"""
from collections import deque
from itertools import combinations
if __package__:
    from .threshold_lattice import _optimal
else:
    from threshold_lattice import _optimal


def _middle(n, E, A, B, target):
    """Walk from A to B one alternating cycle at a time."""
    B = {E[e][0]: e for e in B}
    old = {E[e][0]: e for e in A}
    owner = {E[e][1]: E[e][0] for e in A}
    M = set(A)
    val = sum(E[e][2] for e in M)
    done = set()
    for i in range(n):
        if i in done or B[i] == old[i]:
            continue
        j = i
        M.remove(old[i])
        val -= E[old[i]][2]
        while True:
            done.add(j)
            e = B[j]
            j = owner[E[e][1]]
            if j != i:
                M.remove(old[j])
                val -= E[old[j]][2]
            M.add(e)
            val += E[e][2]
            if val == target:
                return M
            if j == i:
                break
    raise AssertionError("target not straddled")


def _repair(n, E, M):
    """Return a nearest PM, or a path layering (also returned on success)."""
    if len(M) == n:
        return M, None
    row = {E[e][0]: e for e in M}
    col = {E[e][1]: e for e in M}
    s = next(i for i in range(n) if i not in row)
    t = next(i for i in range(n) if i not in col)
    adj = [[] for _ in range(n)]
    for e, (i, j, _) in enumerate(E):
        adj[i].append((j, e))
    d, prev, queue = {s: 0}, {}, deque([s])
    while queue:
        u = queue.popleft()
        for j, e in adj[u]:
            v = n if j == t else E[col[j]][0]
            if v not in d:
                d[v] = d[u] + 1
                prev[v] = (u, e)
                if v != n:
                    queue.append(v)
    assert n in d
    W, v = set(M), n
    while v != s:
        u, e = prev[v]
        if u != s:
            W.remove(row[u])
        W.add(e)
        v = u
    h = d[n]
    sizes = [0] * (h + 1)
    for a in d.values():
        if a <= h:
            sizes[a] += 1
    k = min(range(h // 3, (2*h) // 3 + 1), key=lambda i: sizes[i])
    R = {i for i in range(n) if d.get(i, h+1) <= k}
    C = {E[row[i]][1] for i in R if i != s}
    return W, (R, C, sizes[k], h)


def approximate(n, edges, gap, stats=None):
    if type(n) is not int or n < 0 or type(gap) is not int or gap < 1:
        raise ValueError("n >= 0 and integer gap >= 1 required")
    edges = tuple(edges)
    for i, j, w in edges:
        if not 0 <= i < n or not 0 <= j < n or w not in (0, 1):
            raise ValueError("invalid endpoint or cost")
    if stats is None:
        stats = {}
    stats.update(calls=0, splits=0, attempts=0, branches=0, depth=0)

    def rec(rows, cols, level):
        stats["calls"] += 1
        stats["depth"] = max(stats["depth"], level)
        N = len(rows)
        if not N:
            return {0: ()}
        L = {v: i for i, v in enumerate(sorted(rows))}
        U = {v: j for j, v in enumerate(sorted(cols))}
        ids = [k for k, (i, j, _) in enumerate(edges) if i in L and j in U]
        E = [(L[edges[k][0]], U[edges[k][1]], edges[k][2]) for k in ids]
        A = _optimal(N, E)
        if A is None:
            return {}
        B = _optimal(N, [(i, j, -w) for i, j, w in E])
        def cost(T):
            return sum(E[k][2] for k in T)
        samples = {cost(A): tuple(A), cost(B): tuple(B)}
        while True:
            vals = sorted(samples)
            pair = next(((a, b) for a, b in zip(vals, vals[1:])
                         if b-a > gap), None)
            if pair is None:
                return {a: tuple(sorted(ids[k] for k in S))
                        for a, S in samples.items()}
            a, b = pair
            stats["attempts"] += 1
            M = _middle(N, E, samples[a], samples[b], (a+b)//2)
            W, info = _repair(N, E, M)
            v = cost(W)
            if a < v < b:
                samples[v] = tuple(sorted(W))
                continue
            R, C, cap, dist = info
            assert 2*dist >= b-a-1
            stats["splits"] += 1
            # R has one row more than C has columns. Every PM uses
            # one more outgoing edge than incoming, with at most cap out.
            out = [k for k, (i, j, _) in enumerate(E) if i in R and j not in C]
            inc = [k for k, (i, j, _) in enumerate(E) if i not in R and j in C]
            X = {i for i in rows if L[i] in R}
            Y = {j for j in cols if U[j] in C}
            ans = {}
            for k in range(1, min(cap, len(out), len(inc)+1)+1):
                for P in combinations(out, k):
                    for Q in combinations(inc, k-1):
                        F = tuple(ids[i] for i in P+Q)
                        Z = {edges[e][0] for e in F}
                        J = {edges[e][1] for e in F}
                        if len(Z) != len(F) or len(J) != len(F):
                            continue
                        stats["branches"] += 1
                        sub = rec(X-Z, Y-J, level+1)
                        if not sub:
                            continue
                        other = rec(rows-X-Z, cols-Y-J, level+1)
                        offset = sum(edges[e][2] for e in F)
                        for x, H in sub.items():
                            for y, K in other.items():
                                ans.setdefault(offset+x+y, tuple(sorted(F+H+K)))
            return ans

    return rec(set(range(n)), set(range(n)), 0)
