"""Brace decomposition for Sidon forbidden sets and three exclusions mod 5 or 6.

The dispatcher in forbidden.py also reaches this module via subgroup
reduction. All computations use ordinary integer labels and cyclic groups.
"""
from itertools import combinations_with_replacement, permutations
import mod3


def is_sidon(b, m):
    seen = set()
    for a, c in combinations_with_replacement(b, 2):
        s = (a+c) % m
        if s in seen:
            return False
        seen.add(s)
    return True


def _fit(n, g, excluded, m):
    adj = [[] for _ in range(2*n)]
    for (i, j), labels in g.items():
        if i in excluded or n+j in excluded:
            continue
        for w in labels:
            adj[i].append((n+j, w))
            adj[n+j].append((i, w))
    potentials = [None]*(2*n)
    for i in range(2*n):
        if potentials[i] is not None:
            continue
        potentials[i] = 0
        queue = [i]
        for v in queue:
            for u, w in adj[v]:
                x = (w-potentials[v]) % m
                if potentials[u] is None:
                    queue.append(u)
                    potentials[u] = x
                elif potentials[u] != x:
                    return None
    return potentials


def _edges(g):
    return [(i, j, w) for (i, j), choices in g.items() for w in choices]


def _add(a, b, m):
    return {(x+y) % m for x in a for y in b}


def _small(values, b, m):
    if not values:
        return True
    if len(values) > len(b):
        return False
    first = next(iter(values))
    return any(all((x-first+y) % m in b for x in values) for y in b)


def _tiny(n, g, m):
    table = {v: set() for u, v in g if not u}
    for p in permutations(range(n)):
        if p[0] not in table:
            continue
        vals = {0}
        for i in range(1, n):
            vals = _add(vals, g.get((i, p[i]), ()), m)
        table[p[0]].update(vals)
    return table


def _star(n, g, m):
    for z in range(2*n):
        h = _fit(n, g, {0, z}, m)
        if h is None:
            continue
        total = sum(h)
        table = {}
        for i, j in g:
            if i:
                continue
            base = total-h[0]-h[n+j]
            if z in (0, n+j):
                table[j] = {base % m}
            else:
                table[j] = {(base-h[u]-h[n+v]+w) % m
                            for (u, v), choices in g.items()
                            if u and v != j and z in (u, n+v)
                            for w in choices}
                assert table[j]
        return table
    return None


def _six_quotient(n, g):
    """Modulo 3, at most two sums at each port imply a potential off two stars."""
    import forbidden as fb
    for z in range(2*n):
        if _fit(n, g, {0, z}, 3) is None:
            continue
        table = {}
        for i, j in g:
            if i:
                continue
            options = [None] if z in (0, n+j) else [
                (u, v, w) for (u, v), choices in g.items()
                if u and v != j and z in (u, n+v) for w in choices]
            values = set()
            for other in options:
                rows, cols, fixed = {0}, {j}, 0
                if other is not None:
                    u, v, fixed = other
                    rows.add(u)
                    cols.add(v)
                s = n-len(rows)
                piece = mod3._induce(g, sorted(set(range(n))-rows),
                                     sorted(set(range(n))-cols))
                data = fb._support(s, _edges(piece))
                assert data is not None
                ref = sum(data[1]) % 6
                values.add((ref+fixed) % 6)
                if fb._lift(s, data, 6, {ref: 0}.get) is None:
                    # All completions agree mod 3, leaving just two options.
                    values.add((ref+fixed+3) % 6)
            table[j] = values
        return table
    return None


def _interval(n, g, m):
    """If every port fits a length-two interval, a common centered lift exists."""
    import forbidden as fb
    baseline = {}
    for i, j in g:
        if i:
            continue
        rem = fb._remove(_edges(g), i, j)
        data = fb._support(n-1, rem)
        assert data is not None
        baseline[j] = sum(data[1]) % m
    adjusted = {e: choices if e[0] else {-baseline[e[1]]} for e, choices in g.items()}
    data = fb._support(n, _edges(adjusted))
    lift = fb._lift(n, data, m, {x % m: x for x in range(-2, 3)}.get)
    if lift is None:
        return None
    origin, aug = lift
    table = {}
    for i, j, _, c in aug:
        if i:
            continue
        sub = fb._remove(aug, 0, j)
        low, u, v = fb._opt(n-1, sub)
        high = -fb._opt(n-1, [(a, b, w, -h) for a, b, w, h in sub])[0]
        if high-low > 2:
            return None
        vals = {low, high}
        if high-low == 2:
            for a, b, _, h in sub:
                if h == u[a]+v[b]:
                    continue
                extra = fb._opt(n-2, fb._remove(sub, a, b))
                if extra is not None and h+extra[0] == low+1:
                    vals.add(low+1)
                    break
        table[j] = {(x+origin+c+baseline[j]) % m for x in vals}
    return table


def _leaf(n, g, m, b):
    if n <= 3:
        return _tiny(n, g, m)
    if m == 5 and len(b) == 3:
        if n <= 5:
            return _tiny(n, g, m)
        if any({x, (x+1) % 5, (x+2) % 5} == b for x in b):
            return _interval(n, g, m)
        # Every other triple is an arithmetic progression of step 2, up to sign.
        adjusted = {e: {(2*w) % 5 for w in s} for e, s in g.items()}
        tab = _interval(n, adjusted, m)
        if tab is None:
            return None
        return {v: {(3*w) % 5 for w in s} for v, s in tab.items()}
    if m == 6 and len(b) == 3:
        if len({x % 3 for x in b}) == 2:
            return _six_quotient(n, g)
        if any({x, (x+1) % 6, (x+2) % 6} == b for x in b):
            return _interval(n, g, m)
        raise ValueError("first reduce a forbidden coset to its subgroup")
    return _star(n, g, m)


def _ports(n, g, m, b):
    """Exact translates of subsets of b, or None if a port fails to fit."""
    split = mod3._split(n, g) if n > 3 else None
    if split is None:
        tab = _leaf(n, g, m, b)
        return tab if tab is not None and all(_small(s, b, m) for s in tab.values()) else None

    x, t = split
    outer_rows, outer_cols = set(range(n))-x, set(range(n))-t
    cross = [(u, v, s) for (u, v), s in g.items() if u in outer_rows and v in t]
    if 0 not in x:
        pcols = sorted(t)
        idx = {j: k for k, j in enumerate(pcols)}
        sub = mod3._induce(g, [-1]+sorted(x), pcols)
        for _, v, _ in cross:
            sub[0, idx[v]] = {0}
        inside = _ports(len(pcols), sub, m, b)
        if inside is None:
            return None
        rows, cols = sorted(outer_rows), sorted(outer_cols)
        rmap = {i: k for k, i in enumerate(rows)}
        cmap = {j: k for k, j in enumerate(cols)}
        main = mod3._induce(g, rows, cols)
        new_col = len(cols)
        for u, v, s in cross:
            e = rmap[u], new_col
            if u == 0:
                main[e] = {0}
            else:
                val = main.setdefault(e, set())
                val.update(_add(s, inside[idx[v]], m))
                if not _small(val, b, m):
                    return None
        outside = _ports(len(rows), main, m, b)
        if outside is None:
            return None
        table = {v: (_add(outside[new_col], inside[idx[v]], m)
                     if v in t else outside[cmap[v]]) for u, v in g if u == 0}
        return table if all(_small(s, b, m) for s in table.values()) else None
    pcols = sorted(outer_rows)
    idx = {u: k for k, u in enumerate(pcols)}
    sub = mod3._induce(g, pcols, [-1]+sorted(outer_cols))
    sub = {(v, u): s for (u, v), s in sub.items()}
    for u, _, _ in cross:
        sub[0, idx[u]] = {0}
    inside = _ports(len(pcols), sub, m, b)
    if inside is None:
        return None
    cols = sorted(t)
    cmap = {j: k for k, j in enumerate(cols)}
    main = mod3._induce(g, sorted(x), cols)
    for u, v, s in cross:
        val = main.setdefault((len(x), cmap[v]), set())
        val.update(_add(s, inside[idx[u]], m))
        if not _small(val, b, m):
            return None
    outside = _ports(len(cols), main, m, b)
    if outside is None:
        return None
    return {cols[v]: s for v, s in outside.items()}


def outside(data, m, b):
    """Assumes a nonempty support and a Sidon forbidden set or normalized mod 5/6."""
    inv, _, edges, comp = data
    g = {}
    for i, j, w in edges:
        choices = g.setdefault((i, j), set())
        choices.add(w % m)
        if len(choices) > len(b):
            return True
    if any(not _small(s, b, m) for s in g.values()):
        return True
    p = {r: c for c, r in inv.items()}
    totals = {0}
    for rows in comp:
        piece = mod3._induce(g, rows, [p[r] for r in rows])
        tab = _ports(len(rows), piece, m, b)
        if tab is None:
            return True
        part = set()
        for j, v in tab.items():
            part.update(_add(piece[0, j], v, m))
        totals = _add(totals, part, m)
        if not _small(totals, b, m):
            return True
    return not totals.issubset(b)
