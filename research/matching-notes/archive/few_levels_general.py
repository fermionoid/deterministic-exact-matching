"""Exact spectrum by tight cuts, odd cycle transversals and bipartite prices."""
from collections import Counter, defaultdict
from itertools import product

from general_span import _perfect
from tight_span import _family
from few_levels_bip import spectrum as bipartite


def _color(V, adj):
    c = {}
    for v in sorted(V):
        if v in c:
            continue
        c[v] = 0
        seq = [v]
        for u in seq:
            for t in sorted(adj[u] & V):
                if t not in c:
                    c[t] = 1-c[u]
                    seq.append(t)
                elif c[t] == c[u]:
                    return None
    return c


def _separate(V, adj, need, budget):
    # Vertex-split unit capacity on each vertex. The arc capacities
    # enforcing the two sides are strictly larger than the budget.
    cap = defaultdict(Counter)
    s, t, inf = -2, -1, budget+1
    for v in sorted(V):
        cap[2*v][2*v+1] = 1
        for u in sorted(adj[v] & V):
            cap[2*v+1][2*u] = inf
        if 0 in need[v]:
            cap[s][2*v] = inf
        if 1 in need[v]:
            cap[2*v+1][t] = inf
    for _ in range(budget+1):
        seq, prev = [s], {s: None}
        for u in seq:
            if t in prev:
                break
            for v, c in cap[u].items():
                if c and v not in prev:
                    seq.append(v)
                    prev[v] = u
        if t not in prev:
            return {v for v in V if 2*v in prev and 2*v+1 not in prev}
        v = t
        while v != s:
            u = prev[v]
            cap[u][v] -= 1
            cap[v][u] += 1
            v = u
    return None


def _compress(V, adj, Z, k):
    rest = V-Z
    color = _color(rest, adj)
    assert color is not None
    for a in product((0, 1, 2), repeat=len(Z)):
        if a.count(2) > k:
            continue
        state = dict(zip(sorted(Z), a))
        dead = {v for v in Z if state[v] == 2}
        live = Z-dead
        if any(state[u] == state[v] for u in live for v in adj[u] & live):
            continue
        need = {v: {color[v] ^ state[u] ^ 1 for u in adj[v] & live}
                for v in rest}
        cut = _separate(rest, adj, need, k-len(dead))
        if cut is not None:
            return dead | cut
    return None


def transversal(adj):
    """Minimum number of vertices to delete to obtain a bipartite graph."""
    for k in range(len(adj)+1):
        V, Z = set(), set()
        for v in range(len(adj)):
            V.add(v)
            Z.add(v)
            if len(Z) > k:
                Z = _compress(V, adj, Z, k)
                if Z is None:
                    break
        else:
            return Z


def _local(n, E, stats):
    adj = [set() for _ in range(n)]
    for u, v, _, _ in E:
        adj[u].add(v)
        adj[v].add(u)
    Z = transversal(adj)
    stats["t"] = max(stats["t"], len(Z))
    side = _color(set(range(n))-Z, adj)
    assert side is not None
    out = {}
    for a in product((0, 1), repeat=len(Z)):
        side.update(zip(sorted(Z), a))
        left = [v for v in range(n) if side[v] == 0]
        if 2*len(left) != n:
            continue
        right = [v for v in range(n) if side[v] == 1]
        loc = {v: i for part in (left, right) for i, v in enumerate(part)}
        G, ids = [], []
        for e, (u, v, w, _) in enumerate(E):
            if side[u] == side[v]:
                continue
            if side[u]:
                u, v = v, u
            G.append((loc[u], loc[v], w))
            ids.append(e)
        stats["orientations"] += 1
        values = bipartite(len(left), G)
        stats["l"] = max(stats["l"], len(values))
        for w, M in values.items():
            out[w] = tuple(ids[f] for f in M)
    return out


def spectrum(n, edges, stats=None):
    """Vertices 0..n-1, signed integer edge triples, output price -> edge IDs."""
    E = tuple(edges)
    if n < 0 or any(not (0 <= u < n and 0 <= v < n and isinstance(w, int))
                    for u, v, w in E):
        raise ValueError("invalid instance")
    if stats is None:
        stats = Counter()
    stats.update({k: 0 for k in ("orientations", "l", "t", "cuts", "queries")})
    if n == 0:
        return {0: ()}
    V = frozenset(range(n))
    G = [(u, v, e) for e, (u, v, w) in enumerate(E) if u != v]
    if _perfect(V, G) is None:
        return {}
    pairs = {tuple(sorted((u, v))) for u, v, e in G}
    usable = {(u, v) for u, v in pairs if _perfect(V-{u, v}, G) is not None}
    family = _family(V, usable)
    stats["cuts"] = len(family)
    table = {}
    for S in sorted(family | {V}, key=lambda s: (len(s), sorted(s))):
        proper = [T for T in family if T < S]
        children = [T for T in proper if not any(T < U for U in proper)]
        children.sort(key=min)
        free = S-frozenset().union(*children)
        parts = children+[frozenset([v]) for v in sorted(free)]
        own = {v: i for i, part in enumerate(parts) for v in part}
        m = len(parts)
        inside, cross = [], {}
        for e, (u, v, w) in enumerate(E):
            i, j = own.get(u, m), own.get(v, m)
            if i == j or tuple(sorted((u, v))) not in usable:
                continue
            vals = [(w, (e,))]
            for x in (i, j):
                if x < len(children):
                    vals = [(a+b, I+J) for a, I in vals
                            for b, J in table[children[x], e].items()]
            dest = inside if m not in (i, j) else cross.setdefault(e, [])
            dest.extend((i, j, cost, ids) for cost, ids in vals)
        for port in ([None] if S == V else sorted(cross)):
            choices = inside if port is None else inside + cross[port]
            result = {}
            stats["queries"] += 1
            for t, M in _local(m+int(port is not None), choices, stats).items():
                ids = tuple(sorted(e for f in M for e in choices[f][3] if e != port))
                price = t if port is None else t-E[port][2]
                assert sum(E[e][2] for e in ids) == price
                result[price] = ids
            table[S, port] = result
    return table[V, None]
