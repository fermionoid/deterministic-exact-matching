"""Verify the bad-port line contraction on small bicritical graphs.

Run with python3 -B verify_port_lines.py. For each oriented even shore A we
check every bad (odd column, p), all allowed second poles a, and every next
barrier so obtained. The other even shores are checked simultaneously.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random


def check(n, edges, counts, seed=None):
    V, E = frozenset(range(n)), tuple(edges)
    adj = [[] for _ in V]
    for e, (u, v) in enumerate(E):
        assert u != v
        adj[u].append((v, e))
        adj[v].append((u, e))

    @lru_cache(None)
    def pm(U):
        if not U:
            return ()
        u = min(U)
        for v, e in adj[u]:
            if v in U:
                rest = pm(U-{u, v})
                if rest is not None:
                    return rest+(e,)
        return None

    @lru_cache(None)
    def parts(P):
        left = set(V-P)
        even, odd = set(), set()
        while left:
            Q = [left.pop()]
            for u in Q:
                for v, _ in adj[u]:
                    if v in left:
                        Q.append(v)
                        left.remove(v)
            (odd if len(Q) % 2 else even).add(frozenset(Q))
        return frozenset(even), frozenset(odd)

    @lru_cache(None)
    def ports(p, W):
        return tuple((v, e) for v, e in adj[p] if v in W)

    @lru_cache(None)
    def assign(rows, columns):
        # Deliberately ignore the incidence of the omitted column I.
        assert len(rows) == len(columns)
        if not rows:
            return ()
        p = min(rows)
        for J in columns:
            if ports(p, J):
                tail = assign(rows-{p}, columns-{J})
                if tail is not None:
                    return tail+((p, J),)
        return None

    def double(A, a, b):
        for (u, e), (v, f) in product(ports(a, A), ports(b, A)):
            if u != v:
                rest = pm(A-{u, v})
                if rest is not None:
                    return rest+(e, f)
        return None

    def admissible(P):
        even, odd = parts(P)
        return (len(even) >= 2 and len(odd) == len(P)-2 and
                all(pm(J-{v}) is not None for J in odd for v in J))

    def fill(A, even, I, p, M, mapping):
        # Realize each edge p-v, not merely an unnamed adjacency p-I.
        for B in even-{A}:
            M += pm(B)
        for q, J in mapping:
            t, f = ports(q, J)[0]
            M += pm(J-{t})+(f,)
        for v, e in ports(p, I):
            N = M+pm(I-{v})+(e,)
            assert sorted(t for i in N for t in E[i]) == list(range(n))
            assert sum((E[i][0] in I) != (E[i][1] in I) for i in N) == 1
            assert sum((E[i][0] in A) != (E[i][1] in A) for i in N) == 2
            counts["terminal edge extensions"] += 1

    @lru_cache(None)
    def descend(P, A):
        assert admissible(P)
        even, odd = parts(P)
        assert A in even and all(pm(B) is not None for B in even)
        R = frozenset(p for p in P if ports(p, A))
        assert len(R) >= 2
        doubles = {}
        for a, b in combinations(sorted(R), 2):
            M = double(A, a, b)
            if M is not None:
                doubles[a, b] = M
        assert doubles
        counts["states"] += 1
        counts["missing doubles"] += len(doubles) < len(R)*(len(R)-1)//2
        children, good = set(), []
        for I, p in product(odd, P):
            counts["port tests"] += 1
            counts["nonadjacent tests"] += not ports(p, I)
            others = odd-{I}
            for (a, b), M in doubles.items():
                if p in (a, b):
                    continue
                mapping = assign(P-{a, b, p}, others)
                if mapping is not None:
                    good.append((I, p, M, mapping))
                    break
            else:
                counts["bad ports"] += 1
                counts["bad nonadjacent"] += not ports(p, I)
                counts["bad outside R"] += p not in R
                lines = set()
                for a in R-{p}:
                    L = frozenset(r for r in P if r in (a, p) or
                                  assign(P-{p, a, r}, others) is None)
                    assert R <= L < P and admissible(L)
                    new_even, new_odd = parts(L)
                    assert A in new_even and new_odd <= odd
                    assert any(I <= C for C in new_even)
                    for B in even-{A}:
                        assert any(B <= C for C in new_even-{A})
                        counts["separated ordered pairs"] += len(A)*len(B)
                    counts["lines"] += 1
                    counts["several removed"] += len(P-L) > 1
                    lines.add(L)
                assert len(lines) == 1
                children.update(lines)
        if not children:
            counts["terminals"] += 1
            counts["terminals with columns"] += bool(odd)
            assert len(good) == len(odd)*len(P)
            for I, p, M, mapping in good:
                fill(A, even, I, p, M, mapping)
            return 0
        counts["branching states"] += len(children) > 1
        return 1+max(descend(L, A) for L in children)

    assert all(pm(V-{i, j}) is not None for i, j in combinations(V, 2))
    counts["graphs"] += 1
    if seed is not None:
        candidates = [frozenset(seed)]
    else:
        candidates = (P for t in range(3, n//2)
                      for P in map(frozenset, combinations(V, t)) if admissible(P))
    for P in candidates:
        assert admissible(P)
        counts["initial barriers"] += 1
        for A in parts(P)[0]:
            counts["max depth"] = max(counts["max depth"], descend(P, A))


def test():
    counts = Counter()
    rng = Random(20261220)
    # The two K2 shores see only 0 and 1. Pole 2 has no neighbor outside
    # the triangle I, so in every PM it must be assigned to this same I.
    I = [3, 4, 5]
    E = list(combinations(I, 2))+[(6, 7), (8, 9)]
    E.extend(product(range(3), I))
    E.extend(product((0, 1), range(6, 10)))
    check(10, E, counts, range(3))
    assert counts["bad ports"] == counts["lines"] == 4
    assert counts["max depth"] == 1

    def blocks(t, neighborhoods, R, S, triangles=False, inspect_all=False):
        # All rows of each column have the same neighborhood in that block.
        P = list(range(t))
        E = list(combinations(P, 2))
        n = t
        for g in neighborhoods:
            J = list(range(n, n+(3 if triangles else 1)))
            E.extend(combinations(J, 2))
            E.extend(product(g, J))
            n += len(J)
        for g in (R, S):
            E.append((n, n+1))
            E.extend(product(g, (n, n+1)))
            n += 2
        check(n, E, counts, None if inspect_all else P)

    # The choice of the omitted odd column removes a different single pole.
    for t in range(4, 9):
        blocks(t, [(0, 1, i) for i in range(2, t)], (0, 1), (0, 1))
    # All four-pole singleton neighborhoods satisfying the two-row surplus,
    # with every possible neighborhood of the first K2.
    P = range(4)
    sets = [s for k in (3, 4) for s in combinations(P, k)]
    for I, J in product(sets, repeat=2):
        if len(set(I+J)) < 4:
            continue
        for k in (2, 3, 4):
            for R in combinations(P, k):
                blocks(4, (I, J), R, (2, 3))
    # Noncomplete neighborhoods, triangles and repeated incidence patterns.
    for t in (4, 5, 6, 7):
        for j in range(24):
            C = [{0, 1, i} | {p for p in range(t) if rng.random() < .18}
                 for i in range(2, t)]
            R, S = (rng.sample(range(t), rng.randint(2, t)) for _ in range(2))
            blocks(t, C, R, S, triangles=(j % 4 == 0))
    # Only two rows touch each of the two ends of a path. Some pairs of
    # poles cannot open it together. All barriers are inspected here.
    for t in (3, 4, 5):
        for j in range(12):
            n = 2*t+4
            E = list(combinations(range(t), 2))
            for i in range(t-2):
                E.extend(product((0, 1, i+2), (t+i,)))
            A = list(range(2*t-2, 2*t+2))
            E.extend(zip(A, A[1:]))
            E.append((n-2, n-1))
            for u in A+[n-2, n-1]:
                E.extend((p, u) for p in rng.sample(range(t), 2))
            check(n, E, counts)
    for key in ("bad nonadjacent", "bad outside R", "nonadjacent tests",
                "several removed", "terminal edge extensions", "branching states",
                "missing doubles"):
        assert counts[key], key
    assert counts["max depth"] >= 6
    print(dict(counts))


if __name__ == "__main__":
    test()
