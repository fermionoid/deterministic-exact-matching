"""Exact bipartite spectrum in FPT time in the number of distinct prices.

spectrum(n, edges) -> {price: tuple of original edge indices, in row order}.
Signed integer costs, parallel edges, no promise on the number of levels.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import gcd

from mod_four import _blocks, _validate
from threshold_lattice import _optimal
from span_layers import spectrum as span_spectrum


def _forms(n, E, M):
    """Integral interpolation from costs of simple cycles in closed walks."""
    owner = {E[e][1]: u for u, e in enumerate(M)}
    arc = [(u, owner[j], 0) for u, j, _ in E]
    low = sum(E[e][2] for e in M)
    samples = {M: 0}
    forms = [Counter() for _ in E]

    def walk(root, edges):
        ids, V, pos = [], [root], {root: 0}
        ans = Counter()
        for e in edges:
            u, v, _ = arc[e]
            assert u == V[-1]
            ids.append(e)
            if v not in pos:
                pos[v] = len(V)
                V.append(v)
                continue
            k = pos[v]
            match = list(M)
            for f in ids[k:]:
                match[E[f][0]] = f
            match = tuple(match)
            w = sum(E[f][2] for f in match)-low
            samples[match] = w
            ans[w] += 1
            for u in V[k+1:]:
                del pos[u]
            del V[k+1:]
            del ids[k:]
        assert V == [root] and not ids
        return ans

    for S in _blocks(n, arc, set(), 1):
        root = min(S)
        fwd, rev = defaultdict(list), defaultdict(list)
        for e, (a, b, _) in enumerate(arc):
            if a in S and b in S:
                fwd[a].append((b, e))
                rev[b].append((a, e))

        def paths(adj):
            seq, found = [root], {root: ()}
            for a in seq:
                for b, e in adj[a]:
                    if b not in found:
                        seq.append(b)
                        found[b] = found[a] + (e,)
            return found

        F, R = paths(fwd), paths(rev)
        for u in S:
            for v, e in fwd[u]:
                back = R[v][::-1]
                forms[e] = walk(root, F[u]+(e,)+back)
                forms[e].subtract(walk(root, F[v]+back))
    return samples, forms, low


def _reduce(pivots, v):
    for i in sorted(pivots):
        if v[i]:
            row = pivots[i]
            v = tuple(row[i]*x-v[i]*y for x, y in zip(v, row))
            scale = gcd(*v)
            if scale:
                v = tuple(x//scale for x in v)
    return v


def _eval_form(form, label):
    return sum(c*label[w] for w, c in form.items())


def _eval(weights, match):
    return sum(weights[e] for e in match)


def _proposals(levels, H):
    """All labels of height <= H, with base 0, respecting triple sums."""
    t = len(levels)
    seen, rows = {}, {0: (1,)+(0,)*(t-1)}
    for I in combinations_with_replacement(range(t), 3):
        w = sum(levels[i] for i in I)
        if w not in seen:
            seen[w] = I
        else:
            v = tuple(I.count(j)-seen[w].count(j) for j in range(t))
            r = _reduce(rows, v)
            if any(r):
                rows[next(i for i, x in enumerate(r) if x)] = r
    free = [i for i in range(t) if i not in rows]
    order = sorted(rows, reverse=True)
    domain = [0] + [y for x in range(1, H+1) for y in (x, -x)]
    for values in product(domain, repeat=len(free)):
        if not any(values) or next(x for x in values if x) < 0:
            continue
        v = [0]*t
        for i, x in zip(free, values):
            v[i] = x
        for i in order:
            row = rows[i]
            val = -sum(row[j]*v[j] for j in range(i+1, t))
            v[i], rem = divmod(val, row[i])
            if rem or abs(v[i]) > H:
                break
        else:
            if max(v)-min(v) <= H:
                yield tuple(v)


def _columns(n, E, samples, forms, levels, H, stats):
    """Search integer-valued lifts of small height on the full PM set."""
    pivots, cols = {}, []
    for v in _proposals(levels, H):
        r = _reduce(pivots, v)
        if not any(r):
            continue
        stats["candidates"] += 1
        lab = dict(zip(levels, v))
        q = tuple(_eval_form(form, lab) for form in forms)
        if any(_eval(q, M) != lab[t] for M, t in samples.items()):
            continue
        extrema = []
        for sign in (1, -1):
            M = _optimal(n, [(u, j, sign*q[e]) for e, (u, j, w) in enumerate(E)])
            extrema.append(_eval(q, M))
        if extrema[1]-extrema[0] > H:
            continue
        cols.append((v, q))
        pivots[next(i for i, x in enumerate(r) if x)] = r
        if not any(_reduce(pivots, levels)):
            return cols
    return []


def _separate(cols):
    """Greedy bounded integer linear combination separating the samples."""
    a = (0,)*len(cols[0][0])
    b = (0,)*len(cols[0][1])
    for v, q in cols:
        bad = set()
        for i, x in enumerate(v):
            for j in range(i):
                if x != v[j] and (a[j]-a[i]) % (x-v[j]) == 0:
                    bad.add((a[j]-a[i])//(x-v[j]))
        c = 0
        while c in bad:
            c += 1
        a = tuple(x+c*y for x, y in zip(a, v))
        b = tuple(x+c*y for x, y in zip(b, q))
    assert len(set(a)) == len(a)
    return a, b


def _subset_spectrum(n, graph):
    rows = [[] for _ in range(n)]
    for e, (i, j, w) in enumerate(graph):
        rows[i].append((j, w, e))
    table = {(0, 0): ()}
    for row in rows:
        nxt = {}
        for (mask, total), M in table.items():
            for j, w, e in row:
                if not mask & (1 << j):
                    nxt[mask | (1 << j), total+w] = M+(e,)
        table = nxt
    return {t: M for (_, t), M in table.items()}


def spectrum(n, edges, stats=None, *, force_layers=False):
    if stats is None:
        stats = Counter()
    E = tuple(edges)
    _validate(n, E)
    M = _optimal(n, E)
    if M is None:
        return {}
    samples, forms, low = _forms(n, E, M)
    w = tuple(c for _, _, c in E)
    H = 1
    while True:
        levels = tuple(sorted(set(samples.values())))
        stats["max_samples"] = max(stats["max_samples"], len(samples))
        if len(levels) == 1:
            return {low: M}
        cols = _columns(n, E, samples, forms, levels, H, stats)
        if not cols:
            H *= 2
            continue
        stats["height"] = H
        stats["max_columns"] = max(stats["max_columns"], len(cols))
        if len(cols) == 2:
            v, p = cols[0]
            tests = cols[1:]
        else:
            v, p = _separate(cols)
            tests = cols
        for a, q in tests:
            # With only one column the first coordinate alone suffices.
            key = p if len(cols) == 1 else tuple((H+1)*x+y for x, y in zip(p, q))
            graph = [(u, j, key[i]) for i, (u, j, _) in enumerate(E)]
            seen = set(zip(v, a))
            stats["span_calls"] += 1
            new = []
            # For very small n use a subset table only when n is bounded
            # by the actual parameter. It still uses the compressed costs.
            if not force_layers and n <= min(16, 2*H*len(cols)+2):
                stats["subset_calls"] += 1
                answer = _subset_spectrum(n, graph)
            else:
                answer = span_spectrum(n, graph)
            if len(cols) <= 2:
                return {_eval(w, N): N for N in answer.values()}
            for N in answer.values():
                if (_eval(p, N), _eval(q, N)) not in seen:
                    assert N not in samples
                    new.append(N)
            if new:
                for N in new:
                    samples[N] = _eval(w, N)-low
                stats["restarts"] += 1
                break
        else:
            return {low+t: N for N, t in samples.items()}
