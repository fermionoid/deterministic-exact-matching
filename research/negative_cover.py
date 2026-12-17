"""Negative directed cycle vertex covers for integer arc costs at most one.

See negative-cover.md. Only the standard library and span_flow.py are used.
Input arcs are (tail, head, cost), with physical indices. A fractional
cover is represented by nonnegative integer numerators and a denominator.
The general, nonbipartite matching upper bound is a separate paper proof.
"""
from collections import deque
from fractions import Fraction
from span_flow import assignment


def _check(n, arcs):
    if n < 0 or any(not (0 <= u < n and 0 <= v < n and type(c) is int and c <= 1)
                    for u, v, c in arcs):
        raise ValueError('expected vertices in range and integral costs bounded above by one')


def least_mass(n, arcs, weight):
    """Minimum vertex mass of a negative simple cycle, or None.

    For each start and number of steps, minimize the mass of a walk for
    each endpoint and signed sum. Charge the tail of each arc. Among
    minimum-mass negative closed walks choose a shortest one.
    """
    _check(n, arcs)
    if len(weight) != n or any(x < 0 for x in weight):
        raise ValueError('nonnegative vertex weights required')
    adj = [[] for _ in range(n)]
    for i, (u, v, c) in enumerate(arcs):
        # Capping a very negative arc preserves the sign test on simple cycles.
        adj[u].append((v, max(-n,c), i))
    best = None
    for start in range(n):
        state = {(start, 0): (0, ())}
        for step in range(1, n + 1):
            nxt = {}
            for (u, gain), (mass, path) in state.items():
                cost = mass + weight[u]
                if best and (cost, step) >= best[:2]:
                    continue
                for v, c, i in adj[u]:
                    if v < start:
                        continue
                    key = (v, gain + c)
                    if key not in nxt or cost < nxt[key][0]:
                        nxt[key] = cost, path + (i,)
            state = nxt
            if not state:
                break
            for (v, g), (cost, path) in state.items():
                if v == start and g < 0 and (not best or (cost, step) < best[:2]):
                    best = cost, step, path
    if best is None:
        return None
    mass, length, path = best
    if (len({arcs[i][0] for i in path}) != length or
        sum(arcs[i][2] for i in path) >= 0 or
        any(arcs[i][1] != arcs[j][0] for i, j in zip(path, path[1:] + path[:1]))):
        raise ArithmeticError('invalid negative cycle')
    return mass, path


def fractional(n, arcs):
    """Return a feasible fractional cover with mass at most 2/ln(2) times optimum."""
    _check(n, arcs)
    z = [1] * n
    best = None
    for _ in range(2*n*max(1, n.bit_length())):
        trial = least_mass(n, arcs, z)
        if trial is None:
            return [0] * n, 1
        cost, path = trial
        if best is None or sum(z)*best[1] < sum(best[0])*cost:
            best = z[:], cost
        for i in path:
            z[arcs[i][0]] *= 2
    if best is None:
        return [], 1
    x, d = best
    return [min(v, d) for v in x], d


def stretch(n, arcs, x, denominator):
    """Replace vertex v by a directed chain. Pay gains on external arcs."""
    if denominator < 1 or len(x) != n or min(x, default=0) < 0:
        raise ValueError('invalid cover')
    total = sum(x)
    if not total:
        raise ValueError('use a positive cover mass for a nontrivial graph')
    owners, edges, ends = [], [], []
    for v, weight in enumerate(x):
        first = len(owners)
        owners.extend([v] * max(1, (n*weight+total-1)//total))
        last = len(owners)-1
        ends.append((first, last))
        edges.extend((j, j+1, 0) for j in range(first, last))
    edges.extend((ends[u][1], ends[v][0], c) for u, v, c in arcs)
    return owners, edges, (n*denominator+total-1)//total


def _layers(root, vertices, out):
    todo = deque([root])
    d = {root: 0}
    layers = []
    while todo:
        u = todo.popleft()
        if d[u] == len(layers):
            layers.append([])
        layers[-1].append(u)
        for v in out[u]:
            if v in vertices and v not in d:
                d[v] = d[u]+1
                todo.append(v)
    return layers


def _components(vertices, out, back):
    """Strong components by successive pairs of reachability searches."""
    remaining = set(vertices)
    while remaining:
        root = min(remaining)
        f = {v for layer in _layers(root, remaining, out) for v in layer}
        b = {v for layer in _layers(root, remaining, back) for v in layer}
        part = f & b
        remaining -= part
        yield part


def _split(vertices, out, back, scale, radius):
    for u in sorted(vertices):
        f = _layers(u, vertices, out)
        if len(f) <= 2*radius+1:
            continue
        v = f[-1][0]
        b = _layers(v, vertices, back)
        small = min((f, b), key=lambda s: sum(map(len, s[:radius+1])))
        m = len(vertices)
        size = 1
        for step in range(1, radius+1):
            k = (m//size).bit_length()-1
            layer = small[step]
            if scale * len(layer) < size * k:
                return set(layer)
            size += len(layer)
        raise ArithmeticError('ball failed the growth bound')
    return None


def _dual_cover(n, arcs):
    """Every remaining diagonal is tight, certifying all remaining cycles."""
    if not n:
        return set()
    dual = assignment(n, list(arcs) + [(i, i, 0) for i in range(n)])
    return {i for i in range(n) if dual.rows[i] + dual.cols[i] < 0}


def localized(n, arcs, girth, scale):
    """Separate long distances and cover the residual by assignment duals.

    Precondition for the size bound only: all negative cycles have at least
    girth vertices. A returned cover is valid even without this precondition.
    """
    _check(n, arcs)
    L = max(1, (2*n-1).bit_length())
    if scale < L:
        raise ValueError('scale must be at least ceil(log2(2n))')
    radius = scale*(L.bit_length()+1)
    D = 2*radius
    out = [[] for _ in range(n)]
    back = [[] for _ in range(n)]
    for u, v, c in arcs:
        out[u].append(v)
        back[v].append(u)
    todo = list(_components(range(n), out, back))
    cuts, forced = set(), set()
    while todo:
        part = todo.pop()
        layer = _split(part, out, back, scale, radius)
        if layer:
            cuts.update(layer)
            todo.extend(_components(part-layer, out, back))
        else:
            vs = sorted(part)
            pos = {u: i for i, u in enumerate(vs)}
            inside = [(pos[u], pos[v], c) for u, v, c in arcs
                      if u in part and v in part]
            forced.update(vs[i] for i in _dual_cover(len(vs), inside))
    cap = n if girth <= D+1 else min(n, n*L//scale + n*D//(girth-1-D))
    return cuts, forced, cap


def solve(n, arcs, cover=None):
    """Return an integral cover, a fractional upper bound and a proven cap.

    With a supplied cover, verify its constraints. Otherwise use the
    deterministic doubling routine. The routines prioritize explicit
    guarantees over speed. Input vertices are numbered from zero.
    """
    arcs = list(arcs)
    _check(n, arcs)
    if cover is None:
        x, d = fractional(n, arcs)
    else:
        x, d = cover
        x = list(x)
        if not isinstance(d, int) or d < 1 or any(not isinstance(v, int) for v in x):
            raise ValueError('supply integer numerators and a positive denominator')
        trial = least_mass(n, arcs, x)
        if trial is None:
            return dict(vertices=[], mass='0', cap=0)
        if trial[0] < d:
            raise ValueError('missed a negative cycle')
    if not sum(x):
        return dict(vertices=[], mass='0', cap=0)
    owners, stretched, q = stretch(n, arcs, x, d)
    size = len(owners)
    L = (2*size-1).bit_length()
    J = L.bit_length()
    def cap(c):
        D = 2*c*(J+1)
        return n if q<=D+1 else min(n, size*L//c+size*D//(q-1-D))
    scale = min(range(L, max(q+1, L+1)), key=cap)
    if cap(scale) < n:
        cuts, forced, _ = localized(size, stretched, q, scale)
        chosen = {owners[i] for i in cuts | forced}
        if len(chosen) > cap(scale):
            raise ArithmeticError('missed the guaranteed bound')
    else:
        chosen = set(range(n))
    simpler = _dual_cover(n, arcs)
    if len(simpler) < len(chosen):
        chosen = simpler
    return dict(vertices=sorted(chosen), mass=str(Fraction(sum(x), d)),
                cap=cap(scale), order=size, girth=q, scale=scale)


def ring(k):
    """Odd number k of stages, with one long route and (k+1)/2 shortcuts."""
    if k < 3 or k%2 == 0:
        raise ValueError('use odd k >= 3')
    s = (k+1)//2
    w = k+s
    arcs = []
    for i in range(k):
        a = i*w
        b = ((i+1)%k)*w
        arcs.extend((a+j, a+j+1, 0) for j in range(k-1))
        for u in range(k-1, w):
            for v in [0]+list(range(k, w)):
                arcs.append((a+u, b+v, -1 if u==k-1 else 1))
    return k*w, arcs


def ring_board(k):
    """Return a board, with its diagonal first, whose gains are ring(k)."""
    n, arcs = ring(k)
    end = {i*(k+(k+1)//2)+k-1 for i in range(k)}
    bit = [int(i in end) for i in range(n)]
    edges = [(i, i, b) for i, b in enumerate(bit)]
    edges.extend((i, j, bit[i]+c) for i,j,c in arcs)
    return n, edges
