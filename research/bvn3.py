"""Deterministic perfect matching modulo three on BvN graphs.

See bvn3.md. Research draft, awaiting independent review. The BvN
property is a promise, not tested here. Input vertices are 0,...,n-1.
Parallel edges have distinct indices. Uses NetworkX via holes.py.
"""
from holes import _pm, spectrum


class Inconclusive(RuntimeError):
    """The promise-based inference failed during witness construction."""


_UNKNOWN = object()


def _validate(n, edges, modulus):
    if not isinstance(n, int) or n < 0 or not isinstance(modulus, int) or modulus < 1:
        raise ValueError("need a nonnegative order and a positive modulus")
    out = []
    for u, v, w in edges:
        if (any(not isinstance(x, int) for x in (u, v, w))
                or u == v or not 0 <= min(u, v) <= max(u, v) < n):
            raise ValueError("need distinct valid endpoints and integer weights")
        out.append((u, v, w % modulus))
    return out


def _total(edges, ids, modulus):
    return sum(edges[i][2] for i in ids) % modulus


def _check(n, edges, ids, modulus, forbidden):
    if (sorted(v for i in ids for v in edges[i][:2]) != list(range(n))
            or _total(edges, ids, modulus) in forbidden):
        raise Inconclusive("invalid witness")
    return ids


def _pin(n, edges, e):
    u, v, _ = edges[e]
    numbering = {x: i for i, x in enumerate(x for x in range(n) if x not in (u, v))}
    ids = [i for i, (x, y, _) in enumerate(edges) if x in numbering and y in numbering]
    smaller = [(numbering[edges[i][0]], numbering[edges[i][1]], edges[i][2]) for i in ids]
    return smaller, ids


def _support(n, edges, modulus):
    """One witness per usable edge. Three distinct sums already suffice."""
    ids = dict(enumerate(edges))
    vertices = frozenset(range(n))
    one = _pm(vertices, ids)
    if one is None:
        return {}, []
    tab = {_total(edges, one, modulus): one}
    usable = set(one)
    for i, (u, v, _) in enumerate(edges):
        if i in usable:
            continue
        sub = _pm(vertices - {u, v}, ids)
        if sub is not None:
            match = sub | {i}
            usable.update(match)
            tab[_total(edges, match, modulus)] = match
            if len(tab) == 3:
                break
    return tab, sorted(usable)


def _reduce(n, edges, m):
    """Represent sums in a single order-three coset by F_3 labels.

    Only usable edges remain. Failure implies at least two cosets on
    a BvN graph. The construction never divides by 2 modulo m.
    """
    h = m//3
    if h == 1:
        return edges
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        adj[u].append((v, w))
        adj[v].append((u, w))
    base, sign, root = [0]*n, [0]*n, [None]*n
    for x in range(n):
        if sign[x]:
            continue
        sign[x], root[x] = 1, x
        todo = [x]
        while todo:
            u = todo.pop()
            for v, w in adj[u]:
                if not sign[v]:
                    root[v], sign[v] = x, -sign[u]
                    base[v] = (w-base[u]) % m
                    todo.append(v)
    odd, out = {}, []
    for u, v, w in edges:
        z = w-base[u]-base[v]
        if sign[u] == sign[v]:
            c = odd.setdefault(root[u], sign[u]*z)
            z -= sign[u]*c
        if z % h:
            return None
        out.append((u, v, (z//h) % 3))
    return out


def _three(n, edges, m, forbidden):
    """Two forbidden sums differing by m/3 or 2m/3.

    Return an exact table, at least one allowed witness, or _UNKNOWN.
    With m=3 and forbidden=None, always return an exact table or _UNKNOWN.
    """
    tab, keep = _support(n, edges, m)
    if not tab or len(tab) == 3 or (forbidden is not None and tab.keys()-forbidden):
        return tab
    smaller = _reduce(n, [edges[i] for i in keep], m)
    if smaller is None:
        return _UNKNOWN
    result = spectrum(n, smaller, 3, max_deleted=6)
    if result is None:
        return _UNKNOWN
    out = {}
    for ids in result[1].values():
        match = frozenset(keep[i] for i in ids)
        out[_total(edges, match, m)] = match
    return out


def _peel(n, edges, m, forbidden):
    """Other than orders two and three, peel constant edge faces."""
    active = list(range(len(edges)))
    while active:
        here = [edges[i] for i in active]
        # Remove one edge at a time. An unusable edge is safe to remove.
        for k, e in enumerate(active):
            part, index = _pin(n, here, k)
            result = spectrum(n-2, part, m, max_deleted=0)
            if result is None:
                continue
            for value, ids in result[1].items():
                if (value+edges[e][2]) % m not in forbidden:
                    return frozenset([e]+[active[index[i]] for i in ids])
            del active[k]
            break
        else:
            return _UNKNOWN
    return None


def _decide(n, edges, m, forbidden):
    # None is a negative certificate. _UNKNOWN entails YES under the
    # promise and still needs a witness. Any actual set gives a witness.
    one = _pm(frozenset(range(n)), dict(enumerate(edges)))
    if one is None or _total(edges, one, m) not in forbidden:
        return one
    if n == 0 or len(forbidden) == m:
        return None
    if len(forbidden) == 1:
        h = m
    else:
        a, b = sorted(forbidden)
        d = b-a
        if (3*d) % m == 0:
            tab = _three(n, edges, m, forbidden)
            if tab is _UNKNOWN:
                return _UNKNOWN
            return next((ids for z, ids in tab.items() if z not in forbidden), None)
        if (2*d) % m:
            return _peel(n, edges, m, forbidden)
        h = m//2
    # The first witness lies in the forbidden coset. If every matching
    # has this value in the quotient, there is no allowed matching.
    if spectrum(n, edges, h, max_deleted=0) is not None:
        return None
    return _UNKNOWN


def _finish(n, edges, m, forbidden):
    """Follow one chain of forced edges from a promise-based YES."""
    prefix, index = set(), list(range(len(edges)))
    while n:
        for i, (u, v, w) in enumerate(edges):
            if 0 not in (u, v):
                continue
            smaller, keep = _pin(n, edges, i)
            banned = {(b-w) % m for b in forbidden}
            result = _decide(n-2, smaller, m, banned)
            if result is None:
                continue
            prefix.add(index[i])
            index = [index[j] for j in keep]
            if result is not _UNKNOWN:
                return frozenset(prefix.union(index[j] for j in result))
            n, edges, forbidden = n-2, smaller, banned
            break
        else:
            raise Inconclusive("no extension of a predicted solution, check the BvN promise")
    raise Inconclusive("empty unknown subproblem")


def avoiding(n, edges, forbidden, modulus=3):
    """Return one perfect matching outside at most two forbidden sums.

    A witness is a frozenset of input positions. None certifies that no
    witness exists. Raises Inconclusive if self-reduction fails.
    """
    edges = _validate(n, edges, modulus)
    raw = list(forbidden)
    if any(not isinstance(z, int) for z in raw):
        raise ValueError("integer residues required")
    banned = {z % modulus for z in raw}
    if len(banned) > 2:
        raise ValueError("at most two forbidden residues")
    match = _decide(n, edges, modulus, banned)
    if match is None:
        return None
    if match is _UNKNOWN:
        match = _finish(n, edges, modulus, banned)
    return _check(n, edges, match, modulus, banned)


def mod3(n, edges):
    """Return {residue: witness} for all attainable residues modulo 3."""
    edges = _validate(n, edges, 3)
    tab = _three(n, edges, 3, None)
    if tab is _UNKNOWN:
        tab = {r: _finish(n, edges, 3, set(range(3))-{r}) for r in range(3)}
    for r, witness in tab.items():
        _check(n, edges, witness, 3, set(range(3))-{r})
    return tab
