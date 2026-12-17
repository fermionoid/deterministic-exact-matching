"""Deterministic perfect matching modulo 3 in bipartite multigraphs.

Vertices are 0..n-1 (both shores together). Edges are (u, v, integer weight).
The only non-elementary step used here is the quadratic criterion in the
proof notes. No perfect matchings are enumerated by the solver.
"""


def _orient(n, edges):
    """Validate the graph and orient each edge left to right."""
    if not isinstance(n, int) or n < 0:
        raise ValueError("expected a nonnegative vertex count")
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        if not (isinstance(u, int) and isinstance(v, int) and isinstance(w, int)
                and 0 <= u < n and 0 <= v < n):
            raise ValueError("invalid endpoint or noninteger weight")
        adj[u].append(v)
        adj[v].append(u)
    side = [-1] * n
    for root in range(n):
        if side[root] != -1:
            continue
        side[root] = 0
        queue = [root]
        for u in queue:
            for v in adj[u]:
                if side[v] == -1:
                    side[v] = 1 - side[u]
                    queue.append(v)
                elif side[v] == side[u]:
                    raise ValueError("expected a bipartite graph")
    left = [u for u in range(n) if not side[u]]
    pairs = [(u, v) if not side[u] else (v, u) for u, v, _ in edges]
    return left, adj, pairs


def _allowed(left, adj, pairs, skip_u=-1, skip_v=-1):
    """All edges usable after deleting a left/right pair, or None if infeasible."""
    n = len(adj)
    owner = [-1] * n
    for root in left:
        if root == skip_u:
            continue
        # Augment from root, remembering the path at left vertices only.
        parent = {root: None}
        queue = [root]
        for u in queue:
            for v in adj[u]:
                if v == skip_v:
                    continue
                nxt = owner[v]
                if nxt == -1:
                    while True:
                        owner[v] = u
                        if u == root:
                            break
                        u, v = parent[u]
                    break
                if nxt not in parent:
                    parent[nxt] = (u, v)
                    queue.append(nxt)
            else:
                continue
            break
        else:
            return None

    # Contract the matching. Edge (u,v) can occur iff its directed arc
    # u -> owner[v] lies on a cycle. Matched edges give loops.
    reach = [0] * n
    for u, v in pairs:
        if u != skip_u and v != skip_v:
            reach[u] |= 1 << owner[v]
    for k in left:
        bit = 1 << k
        for u in left:
            if reach[u] & bit:
                reach[u] |= reach[k]
    return [i for i, (u, v) in enumerate(pairs)
            if u != skip_u and v != skip_v and (reach[owner[v]] >> u) & 1]


# Rows over F_3 use two disjoint masks for coefficients +1 and -1.
def _add(a, b, c, d):
    zero_left, zero_right = ~(a | b), ~(c | d)
    return ((a & zero_right) | (zero_left & c) | (b & d),
            (b & zero_right) | (zero_left & d) | (a & c))


def _reduce(a, b, basis):
    while a | b:
        i = (a | b).bit_length() - 1
        pivot = basis.get(i)
        if pivot is None:
            break
        c, d = pivot
        if a >> i:
            c, d = d, c
        a, b = _add(a, b, c, d)
    return a, b


def residues(n, edges):
    """Return the set of attainable total weights modulo 3, possibly empty."""
    edges = [tuple(e) for e in edges]
    left, adj, pairs = _orient(n, edges)
    if n == 0:
        return {0}
    if 2 * len(left) != n:
        return set()
    active = _allowed(left, adj, pairs)
    if active is None:
        return set()
    pairs = [pairs[i] for i in active]
    weights = [edges[i][2] % 3 for i in active]
    m = len(pairs)

    # Diagonal columns x_e^2 represent x_e on matchings. Off-diagonal
    # products that cannot co-occur are zero generators, omitted throughout.
    positive = negative = unit = 0
    for e, ((u, v), w) in enumerate(zip(pairs, weights)):
        if w == 1:
            positive |= 1 << e
        elif w == 2:
            negative |= 1 << e
        if u == 0 or v == 0:
            unit |= 1 << e
    square_pos, square_neg = positive | negative, 0
    basis = {}
    for e, (u, v) in enumerate(pairs):
        # On the face containing e every vertex degree equals x_e.
        # On the remaining usable edges these equations span all affine
        # equalities over F_3 by the bipartite alternating cycle space.
        incidence = [0] * n
        for f in _allowed(left, adj, pairs, u, v):
            i, j = (f, e) if f < e else (e, f)
            bit = 1 << (m + j * (j - 1) // 2 + i)
            x, y = pairs[f]
            incidence[x] |= bit
            incidence[y] |= bit
            if f < e and weights[e] and weights[f]:
                # The cross coefficient in F^2 is 2 w_e w_f = -w_e w_f.
                if weights[e] == weights[f]:
                    square_neg |= bit
                else:
                    square_pos |= bit
        for row in incidence:
            if row:
                a, b = _reduce(row, 1 << e, basis)
                if a | b:
                    k = (a | b).bit_length() - 1
                    basis[k] = (a, b) if a >> k else (b, a)

    # (F-r)^2 - 1 = F^2 + r F + (r^2 - 1) in F_3. Replacing x_e by
    # x_e^2 uses only x_e times a degree equation on the face containing e.
    answers = set()
    for r, (a, b) in enumerate(((0, unit), (positive, negative), (negative, positive))):
        row = _add(square_pos, square_neg, a, b)
        if _reduce(*row, basis) != (0, 0):
            answers.add(r)
    return answers


def find_matching(n, edges, target):
    """Return original edge indices realizing target modulo 3, or None."""
    if not isinstance(target, int):
        raise ValueError("expected an integer target")
    edges = [tuple(e) for e in edges]
    r = target % 3
    if r not in residues(n, edges):
        return None
    chosen = []
    remaining = dict(enumerate(edges))
    vertices = set(range(n))
    while vertices:
        u = min(vertices)
        for i, (a, b, w) in remaining.items():
            if u != a and u != b:
                continue
            rest = vertices - {a, b}
            local = {v: j for j, v in enumerate(sorted(rest))}
            kept = {j: edge for j, edge in remaining.items()
                    if edge[0] in rest and edge[1] in rest}
            smaller = [(local[x], local[y], c) for x, y, c in kept.values()]
            if (r - w) % 3 in residues(len(rest), smaller):
                chosen.append(i)
                vertices, remaining, r = rest, kept, (r - w) % 3
                break
        else:
            raise ArithmeticError("residue decision failed during self-reduction")
    return tuple(chosen)
