"""One interface mark with r >= 3 and |Q| <= 1, Section 99.3.

The core uses the odd groups contracted to single vertices. Its ordinary
exits are coordinated across blocks by a tree with edge labels from P.
The mark uses the remaining 2 - |Q| ordinary positions and all of Q.
"""
from functools import lru_cache
from itertools import combinations, product

if __package__:
    from .exposure_network import rank
    from .flat_menu import menus as flat_menus
    from .hot_modules import _checks, _physical_tree, _subsets, _trees
    from .unweighted import maximum
else:
    from exposure_network import rank
    from flat_menu import menus as flat_menus
    from hot_modules import _checks, _physical_tree, _subsets, _trees
    from unweighted import maximum


def _perfect(vertices, pairs):
    index = {v: i for i, v in enumerate(sorted(vertices))}
    ids, edges = [], []
    for e, (u, v) in pairs:
        if u in index and v in index:
            ids.append(e)
            edges.append((index[u], index[v]))
    chosen = maximum(len(index), edges)
    if 2 * len(chosen) == len(index):
        return tuple(ids[i] for i in chosen)
    return None


def _marks(edges, O, Z, Q, cost):
    """Map each eligible ordinary endpoint tuple to one interface witness."""
    inside, ports, direct = [], [], []
    interfaces = O | Q
    for e, (u, v, c) in enumerate(edges):
        if u in Z and v in Z:
            inside.append((e, (u, v)))
        elif u in interfaces and v in interfaces:
            if c == cost and Q <= {u, v}:
                direct.append(e)
        else:
            if u in Z:
                u, v = v, u
            if v in Z and u in interfaces:
                ports.append((u, v, c, e))

    @lru_cache(None)
    def fill(removed):
        return _perfect(Z - removed, inside)

    result = {}
    for e in direct:
        A = tuple(sorted(set(edges[e][:2]) - Q))
        fixed = fill(frozenset())
        if fixed is not None:
            result.setdefault(A, (e,) + fixed)
    for (u, a, cu, e), (v, b, cv, f) in combinations(ports, 2):
        if u == v or a == b or cu + cv != cost or not Q <= {u, v}:
            continue
        A = tuple(sorted({u, v} - Q))
        if A not in result:
            fixed = fill(frozenset([a, b]))
            if fixed is not None:
                result[A] = (e, f) + fixed
    return result


def _transfers(rows, Q, tree):
    # Keeping the edges assigned to distinct marked endpoints reabsorbs
    # those endpoints and leaves exactly one ordinary exit per component.
    incident = [[u for u, edge in zip(rows, tree) if i in edge]
                for i in range(2 - len(Q))]
    return frozenset(Q.union(labels) for labels in product(*incident)
                     if len(set(labels)) == len(labels))


def _tests(rows, Q, tree):
    if not Q:
        return _checks(rows, tree)
    # Only slot 0 is marked. A pair can be transferred precisely when
    # it contains the Q row and a tree edge incident with slot 0.
    D = _transfers(rows, Q, tree)
    checks, alternatives = [], []
    for J in _subsets(rows):
        comp = list(range(len(rows) + 1))
        for u, (a, b) in zip(rows, tree):
            if u not in J:
                comp = [comp[a] if x == comp[b] else x for x in comp]
        pieces = {}
        for j, label in enumerate(comp):
            if label != comp[0]:
                pieces.setdefault(label, []).append(j)
        for positions in product(*pieces.values()):
            X = tuple(sorted(positions)) + tuple(~u for u in rows if u not in J)
            checks.extend((X, (0,) + X))
            alternatives.append((X, X))
    return checks, alternatives, D


def _recovery(slots, fixed):
    def restore_paid(X):
        X = frozenset(X)
        if len(X) != len(slots) or any(len(U & X) != 1 for U in slots):
            raise ValueError("expected one ordinary exit per slot")
        return fixed
    return restore_paid


def menus(edges, block, P, Q, cost, *, force=False):
    """Yield ((tree, D), bad_o, slots, restore_paid) for ordinary blocks.

    Input edge IDs are local indices, vertex IDs need not be contiguous.
    P rows attach to odd groups, Q rows to ordinary vertices or Z. The
    tree lists one edge per sorted P row on vertices 0..len(P), with the
    first 2-len(Q) positions reserved for the mark. D is a frozenset of
    transferable row pairs, each a frozenset of actual row IDs.

    Each slot and bad_o is a frozenset of ordinary vertices. On any
    transversal X of slots, restore_paid(X) returns the indices covering
    the mark's ordinary positions, Z and Q only. Core edges are assigned
    separately after distributing the rows. force exercises flat_menus.
    """
    edges = tuple(edges)
    O, groups, Z = block
    P, Q = frozenset(P), frozenset(Q)
    p, q = len(P), len(Q)
    if p + q < 3 or q > 1 or len(groups) + 1 != len(O):
        raise ValueError("expected an ordinary block, r >= 3 and q <= 1")
    if p > len(groups) or cost not in range(3 - q):
        return
    marks = _marks(edges, O, Z, Q, cost)
    if not marks:
        return

    # Contraction is valid because each odd group has exactly one exit.
    rows = tuple(sorted(P))
    leaders = tuple(min(group) for group in groups)
    T = frozenset(leaders)
    owner = {v: t for t, group in zip(leaders, groups) for v in group}
    adj = {t: set() for t in T}
    for u, v, _ in edges:
        if v in owner:
            u, v = v, u
        if u in owner and (v in O or v in P):
            adj[owner[u]].add(v)
    core = tuple((t, v) for t in sorted(T) for v in sorted(adj[t]))
    if not P <= {v for _, v in core}:
        return
    root = min(O)
    anchor = _perfect(T | (O - {root}), enumerate(core))
    if anchor is None:
        raise ValueError("the ordinary block has no singleton exposure at its root")
    sources = tuple(sorted(P | {root}))
    rules = {v: tuple(sorted(adj[t] - {v})) for t, v in (core[i] for i in anchor)}

    @lru_cache(None)
    def bad(D):
        H = O | P
        for J in D:
            for A in marks:
                W = (P - J).union(A)
                if rank(sources, rules, W) == p:
                    H = frozenset(v for v in H if v in W or
                                  rank(sources, rules, W | {v}) == p)
                    if not H:
                        return H
        return H

    seen = set()
    if not force and len(O) <= (p + q + 2)**2:
        # The physical tree routine wants two named positions at its front.
        # When q=1 the first ordinary exit supplies the second position.
        local = set(core)
        for A, fixed in marks.items():
            for S in combinations(sorted(O.difference(A)), p + q - 1):
                B = A + S
                pm = _perfect(T | P | O.difference(B), enumerate(core))
                if pm is None:
                    continue
                fake = tuple(core[i] + (0,) for i in pm) + (B[:2] + (1,),)
                tree = _physical_tree(O, T, rows, B[2:], range(len(fake)), local, fake)
                D = _transfers(rows, Q, tree)
                slots = tuple(frozenset([v]) for v in S)
                if (tree, slots) not in seen:
                    seen.add((tree, slots))
                    yield (tree, D), bad(D) & O, slots, _recovery(slots, fixed)
        return

    # The positions, including mark endpoints, are grouped before looking
    # up an actual mark. Never enumerate tuples of real endpoints here.
    a = 2 - q
    candidates = frozenset(v for A in marks for v in A)
    domains = [candidates] * a + [O] * (p + q - 1)
    for tree in _trees(rows):
        checks, alternatives, D = _tests(rows, Q, tree)
        # Witness the same withdrawals on every transversal of this box,
        # even when the universal test has no bad ordinary points.
        checks.extend(tuple(range(a, p + 1)) + tuple(~v for v in sorted(J & P))
                      for J in D)
        H = bad(D)
        for box in flat_menus(sources, rules, O, domains, checks, H, alternatives,
                              force=True):
            slots = box[a:]
            if (tree, slots) in seen:
                continue
            for A, fixed in marks.items():
                if all(any(v in bucket for v in A) for bucket in box[:a]):
                    seen.add((tree, slots))
                    yield (tree, D), H & O, slots, _recovery(slots, fixed)
                    break
