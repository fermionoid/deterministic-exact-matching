"""Fixed-root two-hole tables by reverse induction (§118), for small graphs.

induced_peel(vertices, edges, y) returns {x: {fee: original edge ids}}.
The three reference oracles here are exhaustive barrier separation, ordinary
optimization by subset DP and a scalar spectrum on the *original* induced
subgraph. The latter can be supplied as scalar(U), returning fee -> edge ids.
No structural oracle is asked for a joint histogram or a spectrum.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations

from port_factors import floor_counts, neg, plus, take
from verify_port_peel import barriers, diameter, oracle


class Layer:
    """Old edges keep their ids. The keys of modes other than None are new edges."""

    def __init__(self, V, edges, parent=None, A=None, modes=None):
        self.V, self.edges, self.parent, self.A = V, edges, parent, A
        self.depth = 0 if parent is None else parent.depth+1
        self.c, self.m = 0, Counter()
        self.modes = modes or {}
        self.virtual = frozenset(self.modes)-{None}
        self.by_pair = {frozenset(edges[e][:2]): e for e in self.virtual}
        if parent is not None:
            self.c = parent.c+modes[None].low
            self.m = plus(parent.m, modes[None].a)
        self.adj = {u: [] for u in V}
        for e, (u, v, _, _) in edges.items():
            self.adj[u].append((v, e))
            self.adj[v].append((u, e))

    def linear(self, M):
        return (sum(self.edges[e][2] for e in M),
                plus(*(self.edges[e][3] for e in M)))

    def optimize(self, U, price=None, skip=None):
        """One ordinary weighted PM. None denotes infeasible, () a valid PM."""
        @lru_cache(None)
        def solve(S):
            if not S:
                return 0, ()
            u, best = min(S), None
            for v, e in self.adj[u]:
                if e == skip or v not in S:
                    continue
                rest = solve(S-{u, v})
                if rest is None:
                    continue
                val = rest[0]+(price(e) if price else 0)
                if best is None or val < best[0]:
                    best = (val, rest[1]+(e,))
                if price is None:
                    break
            return best
        pair = solve(U)
        return pair[1] if pair else None

    def base(self, U):
        columns = {k for u in U for v, e in self.adj[u]
                   if v in U for k in self.edges[e][3]}
        ans = self.m.copy()
        for k in columns:
            def cost(e):
                return self.edges[e][3][k]
            ans[k] += sum(cost(e) for e in self.optimize(U, cost))
        return plus(ans)

    def covered(self, M):
        endpoints = [v for e in M for v in self.edges[e][:2]]
        assert len(set(endpoints)) == len(endpoints)
        return frozenset(endpoints)


class Mode:
    def __init__(self, d, table, types, stats):
        self.d, self.table, self.low = d, table, min(table)
        self.name = None
        self.a = d.copy()
        if len(table) > 1:
            self.name = len(types)
            D = tuple(sorted(c-self.low for c in table))
            stats["repeated sets"] += D in types.values()
            types[self.name] = D
            self.a = plus(d, Counter({self.name: 1}))


def induced_peel(vertices, edges, y, stats=None, scalar=None, audit=None):
    """Use distinct names even for equal fee sets. See verify_induced_ports.py
    for the optional independent structural-table audit callback.
    """
    V, original = frozenset(vertices), tuple(edges)
    stats = Counter() if stats is None else stats
    if scalar is None:
        scalar = oracle(V, original)
    root = Layer(V, {e: (u, v, w, Counter())
                     for e, (u, v, w) in enumerate(original)})
    opt = [root.optimize(V, lambda e: sign*original[e][2]) for sign in (1, -1)]
    K = root.linear(opt[1])[0]-root.linear(opt[0])[0]
    types = {}
    next_edge = len(original)

    def expand(price, M, bag, counts):
        assert all(v >= 0 for v in counts.values())
        row = {price: (M, bag)}
        for name, copies in counts.items():
            for _ in range(copies):
                row = {s+t: (N, B+((name, t),))
                       for s, (N, B) in row.items() for t in types[name]}
        return row

    def inspect(kind, H, U, table, omit=None):
        if audit is not None:
            audit(kind, H, U, table, types, omit)

    def induced(H, U, outside, bound):
        """Return (115). Exactly one recursive call, including for many modes."""
        assert U <= H.V and U.isdisjoint(H.covered(outside))
        holes = H.V-U-H.covered(outside)
        assert not holes or (len(holes) == 2 and y in holes)
        if H.parent is None:
            assert U < V
            stats["scalar calls"] += 1
            table = {w: (tuple(M), ()) for w, M in scalar(U).items()}
            stats["scalar fees"] += len(table)
            stats["empty vertex calls"] += not U
            stats["span over K"] += diameter(table) > K
            for w, (M, _) in table.items():
                assert H.covered(M) == U and H.linear(M)[0] == w
        else:
            G, A, W = H.parent, H.A, H.virtual
            first = H.optimize(U)
            used, ext = W.intersection(first), W.intersection(outside)
            assert len(used)+len(ext) <= 1
            e = next(iter(used), None)
            if e is None:
                variable = bool(W.intersection(H.optimize(U, lambda i: -int(i in W))))
            else:
                variable = H.optimize(U, skip=e) is not None
            if not variable:
                stats["forced closed" if e is None else "forced virtual"] += 1
                stats["virtual outside"] += bool(ext)
                i = next(iter(ext), e)
                I, _ = next(iter(H.modes[i].table.values()))
                E = tuple(t for t in outside if t not in W)+I
                F = () if e is None else (e,)
                child = induced(G, U-H.covered(F), E, bound)
                table = {w+H.modes[e].low: (N+F, bag)
                         for w, (N, bag) in child.items()}
            else:
                assert not ext
                stats["variable"] += 1
                table = {}
                for w, (M, bag) in induced(G, U | A, outside, bound).items():
                    I = tuple(i for i in M if i not in H.edges)
                    rest = tuple(i for i in M if i in H.edges)
                    ports = G.covered(I)-A
                    e = H.by_pair[ports] if ports else None
                    mode = H.modes[e]
                    c, m = G.linear(I)
                    picked, remaining = take(bag, plus(m, neg(mode.d)))
                    stats["retagged choices"] += len(picked)
                    digit = c+sum(a for _, a in picked)-mode.low
                    if mode.name is not None:
                        assert digit in types[mode.name]
                        remaining += ((mode.name, digit),)
                    else:
                        assert digit == 0
                    table[w] = (rest+(() if e is None else (e,)), remaining)
        assert table and diameter(table) <= bound
        inspect("induced", H, U, table)
        return table

    def local(H, A, x=None, p=None, q=None):
        """Compute (110) by induced queries. Only double openings need branches."""
        U = A if p is None else (A-{x}) | {p} if q is None else A | {p, q}
        bound = K if x is None else 3*K
        exterior = H.optimize(H.V-U-({x, y} if x is not None else set()))
        branches = [()]
        if q is not None:
            branches = [(e, f) for u, e in H.adj[p] for v, f in H.adj[q]
                        if u in A and v in A and u != v]
        rows = []
        for F in branches:
            S = U-H.covered(F)
            if H.optimize(S) is None:
                continue
            assert exterior is not None
            c, m = H.linear(F)
            b = plus(m, neg(H.m), H.base(S))
            rows.append((F, c-H.c, b, induced(H, S, F+exterior, bound)))
        if not rows:
            return None
        d = floor_counts([b for _, _, b, _ in rows])
        table = {}
        for F, shift, b, row in rows:
            delta = plus(b, neg(d))
            if F:
                stats["double branches"] += 1
                stats["double increments"] += bool(delta)
            for w, (M, bag) in row.items():
                table.update(expand(w+shift, M+F, bag, delta))
        assert diameter(table) <= bound
        inspect("local", H, U, table, None if q is None else {p, q})
        return d, table

    def descend(H):
        nonlocal next_edge
        stats["layers"] += 1
        stats["depth"] = max(stats["depth"], H.depth)
        raw = [edge[:3] for edge in H.edges.values()]
        tab = barriers(H.V, raw)
        parts = {abc for (x, t), L in tab.items() if t == y for abc in L}
        bases = {x: H.base(H.V-{x, y}) for x in H.V-{y}}
        if not parts:
            stats["terminals"] += 1
            tables = {x: induced(H, H.V-{x, y}, (), 3*K) for x in bases}
            return bases, tables

        A, _, R = min(parts, key=lambda z: (len(z[0]), sorted(z[0]), sorted(z[1])))
        assert all((x, p) not in tab for x in A for p in R)
        keep = {e: val for e, val in H.edges.items() if A.isdisjoint(val[:2])}
        closed = Mode(*local(H, A), types, stats)
        modes = {None: closed}
        for p, q in combinations(sorted(R), 2):
            row = local(H, A, p=p, q=q)
            if row is not None:
                item = modes[next_edge] = Mode(*row, types, stats)
                keep[next_edge] = (p, q, item.low-closed.low, plus(item.a, neg(closed.a)))
                next_edge += 1
        child = Layer(H.V-A, keep, H, A, modes)
        bp, sub = descend(child)
        out = {x: {} for x in bases}
        for z, row in sub.items():
            add = plus(bp[z], neg(bases[z]))
            for w, (M, bag) in row.items():
                hit = child.virtual.intersection(M)
                assert len(hit) <= 1
                mode = modes[next(iter(hit), None)]
                rest = tuple(i for i in M if i not in hit)
                for fee, (_, B) in expand(w, M, bag, add).items():
                    req = Counter() if mode.name is None else Counter({mode.name: 1})
                    taken, left = take(B, req)
                    I, inner = mode.table[mode.low+sum(d for _, d in taken)]
                    out[z][fee] = (rest+I, left+inner)
        for x in A:
            for p in R:
                single = local(H, A, x, p)
                if single is None:
                    continue
                d, row = single
                add = plus(bp[p], neg(closed.a), d, neg(bases[x]))
                stats["single increments"] += bool(add)
                for w, (M, bag) in sub[p].items():
                    assert child.virtual.isdisjoint(M)
                    for fee, (_, B) in expand(w-closed.low, M, bag, add).items():
                        for t, (I, inner) in row.items():
                            out[x][fee+t] = (M+I, B+inner)
        for x, table in out.items():
            inspect("lift", H, H.V-{x, y}, table)
        return bases, out

    _, out = descend(root)
    stats["columns"] += len(types)
    for x, table in out.items():
        for w, (M, bag) in table.items():
            assert not bag and root.covered(M) == V-{x, y} and root.linear(M)[0] == w
    return {x: {w: M for w, (M, _) in row.items()} for x, row in out.items()}
