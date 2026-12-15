"""Exact fixed-y peeling, with normalized residual fee sets.

reference_peel uses exhaustive oracles for the structural and small-span tasks.
The contraction, histogram shifts, and witness reconstruction are explicit.
Prices are signed. A histogram key D is a sorted tuple containing 0.
"""
from collections import Counter
from itertools import combinations

from verify_port_peel import barriers, oracle, diameter


def plus(*xs):
    ans = Counter()
    for x in xs:
        ans.update(x)
    return Counter({k: v for k, v in ans.items() if v})


def neg(x):
    return Counter({k: -v for k, v in x.items()})


def token(D):
    return Counter({D: 1}) if len(D) > 1 else Counter()


def floor_counts(rows):
    keys = set().union(*(set(row) for row in rows))
    return Counter({D: min(r[D] for r in rows) for D in keys})


def append_tokens(price, M, bag, cnt):
    """Price -> (matching ids, token selections), all copies distinguishable."""
    assert all(k >= 0 for k in cnt.values())
    ans = {price: (M, bag)}
    for D, k in cnt.items():
        for _ in range(k):
            ans = {c+d: (M, g+((D, d),))
                   for c, (M, g) in ans.items() for d in D}
    return ans


def take(bag, counts):
    req = counts.copy()
    assert all(k >= 0 for k in req.values())
    got, rest = [], []
    for D, d in bag:
        if req[D]:
            req[D] -= 1
            got.append((D, d))
        else:
            rest.append((D, d))
    assert not any(req.values())
    return tuple(got), tuple(rest)


def table(choices):
    """Small-span oracle stand-in. A choice has label c and histogram m."""
    b = floor_counts([m for M, c, m in choices])
    T = {}
    for M, c, m in choices:
        T.update(append_tokens(c, M, (), plus(m, neg(b))))
    assert T
    return b, T


def summarize(d, T):
    low = min(T)
    D = tuple(sorted(t-low for t in T))
    return low, plus(d, token(D)), D


def reference_peel(V, edges, y, stats=None):
    if stats is None:
        stats = Counter()
    V = frozenset(V)
    E = tuple((a, b, c, Counter()) for a, b, c in edges)
    K = diameter(oracle(V, edges)(V))

    def descend(V, E, c0, m0, depth):
        stats["depth"] = max(stats["depth"], depth)
        stats["nodes"] += 1
        adj = {v: [] for v in V}
        raw = []
        for i, (a, b, c, m) in enumerate(E):
            adj[a].append((b, i))
            adj[b].append((a, i))
            raw.append((a, b, c))

        def match(U, forbid=frozenset(), M=()):
            if not U:
                yield M
                return
            u = min(U)
            for v, i in adj[u]:
                if v in U and i not in forbid:
                    yield from match(U-{u, v}, forbid, M+(i,))

        def label(M, total):
            return (M, (c0 if total else 0)+sum(E[i][2] for i in M),
                    plus(m0 if total else Counter(), *(E[i][3] for i in M)))

        def choices(U, total=False, forbid=frozenset()):
            return [label(M, total) for M in match(frozenset(U), forbid)]

        def check_witness(w, b, M, bag):
            _, c, m = label(M, True)
            assert plus(m, neg(b)) == Counter(D for D, d in bag)
            assert all(d in D for D, d in bag)
            assert c+sum(d for D, d in bag) == w

        # Regression tests only. The actual base vectors can be obtained by
        # minimizing each of the affine coordinates separately.
        current = choices(V, True)
        for M, _, m in current:
            assert all(k >= 0 for k in m.values())
            assert sum(m.values()) <= depth
        assert diameter(table(current)[1]) <= K
        truths = {x: choices(V-{x, y}, True) for x in V-{y}}
        for row in truths.values():
            for M, c, m in row:
                assert all(k >= 0 for k in m.values())
                assert sum(m.values()) <= depth
                stats["max equal copies"] = max(stats["max equal copies"], max(m.values(), default=0))
        truth = {x: table(row) for x, row in truths.items()}
        tab = barriers(V, raw)
        parts = {abc for (x, t), all_parts in tab.items() if t == y
                 for abc in all_parts}
        if not parts:
            stats["terminal"] += 1
            return truth
        A, P, R = min(parts, key=lambda z: (len(z[0]), sorted(z[0]), sorted(z[1])))
        assert all((x, r) not in tab for x in A for r in R)
        F = V-A
        closed = table(choices(A))
        l0, a0, D0 = summarize(*closed)
        assert D0[-1] <= K
        stats["multiple closed"] += len(D0) > 1
        E1, mapping, opened = [], [], {}
        for i, e in enumerate(E):
            if e[0] in F and e[1] in F:
                E1.append(e)
                mapping.append(i)
        for p, q in combinations(sorted(R), 2):
            forbid = frozenset(i for i, e in enumerate(E) if {e[0], e[1]} == {p, q})
            row = choices(A | {p, q}, forbid=forbid)
            if not row:
                continue
            d, T = table(row)
            lo, a, D = summarize(d, T)
            assert D[-1] <= K
            opened[len(E1)] = (d, T, lo, D)
            E1.append((p, q, lo-l0, plus(a, neg(a0))))
            mapping.append(None)
        stats["signed edges"] += sum(any(v < 0 for v in m.values()) for *_, m in E1)
        sub = descend(F, E1, c0+l0, plus(m0, a0), depth+1)
        bases = {x: floor_counts([m for M, c, m in L]) for x, L in truths.items()}
        out = {x: (b, {}) for x, b in bases.items()}

        for z in F-{y}:
            bz, W = sub[z]
            b, dest = out[z]
            inc = plus(bz, neg(b))
            stats["outer returns"] += bool(inc)
            for w, (N, g) in W.items():
                hit = [j for j in N if j in opened]
                assert len(hit) <= 1
                if hit:
                    _, T, lo, D = opened[hit[0]]
                else:
                    T, lo, D = closed[1], l0, D0
                rest = tuple(mapping[j] for j in N if j not in opened)
                for fee, (_, pool) in append_tokens(w, N, g, inc).items():
                    assigned, left = take(pool, token(D))
                    inner_price = lo+(assigned[0][1] if assigned else 0)
                    I, h = T[inner_price]
                    dest[fee] = (I+rest, h+left)
                stats["outer lifts"] += 1

        for x in A:
            b, dest = out[x]
            for p in R:
                L = choices((A-{x}) | {p})
                if not L:
                    continue
                d, T = table(L)
                bp, W = sub[p]
                inc = plus(bp, d, neg(a0), neg(b))
                stats["inner returns"] += bool(inc)
                stats["single shifts with subtraction"] += any(a0.values())
                for w, (N, g) in W.items():
                    assert all(j not in opened for j in N)
                    rest = tuple(mapping[j] for j in N)
                    for fee, (_, pool) in append_tokens(w-l0, N, g, inc).items():
                        for local, (I, h) in T.items():
                            dest[fee+local] = (I+rest, h+pool)
                            stats["single lifts"] += 1

        for x, (b, T) in out.items():
            assert b == truth[x][0] and set(T) == set(truth[x][1])
            for w, (M, g) in T.items():
                assert sorted(v for i in M for v in E[i][:2]) == sorted(V-{x, y})
                check_witness(w, b, M, g)
                stats["checked lifts"] += 1
        return out

    result = descend(V, E, 0, Counter(), 0)
    return {x: {w: M for w, (M, _) in t.items()} for x, (b, t) in result.items()}
