"""A square-root rounding guarantee for the negative-cycle LP with unit arc costs.

The median cut only needs long distances between two large vertex sets,
chosen from a current improving cycle. No all-pairs diameter test is used.
"""
from fractions import Fraction
from math import isqrt
from negative_cover import (_check, _components, _dual_cover, fractional,
                            least_mass, stretch)
from span_flow import assignment


def blocks(data, width):
    """Cyclic arc list (tail,cost). Divide its vertices into long intervals."""
    if width < 1 or len(data) < 3*width:
        raise ValueError('need at least three blocks')
    starts = list(range(0, len(data)-width+1, width))
    out = []
    cost = 0
    for j, i in enumerate(starts):
        stop = starts[j+1] if j+1<len(starts) else len(data)
        pts = []
        for v, c in data[i:stop]:
            pts.append((cost, v))
            cost += c
        pts.sort()
        threshold = pts[len(pts)//2][0]
        lo = {v for c,v in pts if c <= threshold}
        hi = {v for c,v in pts if c >= threshold}
        out.append((threshold, lo, hi))
    return out, cost


def certificate(data, width, distance):
    """A later low set and earlier high set, including across the wrap."""
    groups, cost = blocks(data, width)
    for j, (value, lo, hi) in enumerate(groups):
        k = (j+1)%len(groups)
        other, low, high = groups[k]
        if k == 0:
            other += cost
        if value-other > distance:
            return low, hi, value-other, k == 0
    return None


def _ball(roots, part, out, radius):
    reached = set(roots)
    layers = [reached.copy()]
    for _ in range(radius):
        nxt = {v for u in layers[-1] for v in out[u] if v in part and v not in reached}
        if not nxt:
            break
        layers.append(nxt)
        reached.update(nxt)
    return reached, layers


def _boundary(part, src, dst, out, back, scale, radius, adaptive):
    x, a = _ball(src, part, out, radius)
    y, b = _ball(dst, part, back, radius)
    if x & y:
        raise ValueError('the supplied lower bound on negative girth fails')
    layers = a if len(x)<=len(y) else b
    size = len(layers[0])
    for layer in layers[1:]:
        factor = (len(part)//size).bit_length()-1 if adaptive else 1
        if scale*len(layer) < size*factor:
            return layer, size
        size += len(layer)
    raise ArithmeticError('exhausted a small ball in a strong component')


def _cycle_list(n, arcs, ids):
    route = {arcs[i][0]: arcs[i][1:] for i in ids}
    for u in range(n):
        if u not in route:
            continue
        seq = []
        v = u
        while v in route:
            nxt, c = route.pop(v)
            seq.append((v,c))
            v = nxt
        assert v == u
        yield seq


def _separate(vs, edges, width, distance):
    """A controlled-cost cover or a median certificate for one negative cycle."""
    n = len(vs)
    if n < 8*width:
        return set(), None
    options = edges+[(i,i,0) for i in range(n)]
    dual = assignment(n, options)
    if -dual.value*width <= n*distance:
        return {vs[i] for i in range(n) if dual.rows[i]+dual.cols[i]<0}, None
    for seq in _cycle_list(n, options, dual.ids):
        if -sum(c for v,c in seq)*width > len(seq)*distance:
            if len(seq)<8*width:
                raise ValueError('the supplied lower bound on negative girth fails')
            data = [(vs[i],c) for i,c in seq]
            info = certificate(data, width, distance)
            if not info:
                raise ArithmeticError('missing adjacent median drop')
            return None, info
    raise ArithmeticError('missing improving cycle')


def round_girth(n, arcs, girth, *, scale=None, adaptive=False):
    """Cover assuming all negative cycles have at least girth vertices.

    Only use this interface when the girth promise is established. Use solve
    to start from a graph or a cover whose feasibility still needs checking.
    """
    _check(n, arcs)
    if not isinstance(girth,int) or girth<1 or (scale is not None and (not isinstance(scale,int) or scale<1)):
        raise ValueError("expected positive integer bounds")
    width = girth//8
    if width < 1 or girth>n:
        if girth>n:
            return dict(vertices=[], cuts=0, dual=0, cap=0)
        return dict(vertices=sorted(_dual_cover(n, arcs)), cuts=0, cap=n)
    levels = ((2*n+width-1)//width-1).bit_length()
    if adaptive:
        # Dyadic growth, starting from at least width/2 vertices.
        scale = scale or max(levels, isqrt(width*levels//(2*(levels.bit_length()+1))))
        if scale < levels:
            raise ValueError('adaptive scale must cover all growth levels')
        radius = sum((scale+j-1)//j for j in range(1, levels+1))
    else:
        scale = scale or max(1,isqrt(width//2))
        radius = scale*levels
    distance = 2*radius
    if distance+4*width>girth:
        return dict(vertices=sorted(_dual_cover(n, arcs)), cuts=0, cap=n)
    out, back = [[] for _ in range(n)], [[] for _ in range(n)]
    for u,v,c in arcs:
        out[u].append(v)
        back[v].append(u)
    cuts, final = set(), set()
    sizes = []
    todo = list(_components(range(n), out, back))
    while todo:
        part = todo.pop()
        if len(part)<girth:
            continue
        vs = sorted(part)
        pos = {v:i for i,v in enumerate(vs)}
        edges = [(pos[u],pos[v],c) for u,v,c in arcs if u in part and v in part]
        pins, bad = _separate(vs, edges, width, distance)
        if bad is None:
            final.update(pins)
        else:
            src, dst, drop, wrapped = bad
            cut, size = _boundary(part, src, dst, out, back, scale, radius, adaptive)
            cuts.update(cut)
            sizes.append((size,len(cut),drop,int(wrapped)))
            todo.extend(_components(part-cut, out, back))
    cap = min(n, n*levels//scale+n*distance//width)
    if len(cuts)>n*levels//scale or len(final)>n*distance//width:
        raise ArithmeticError('violated a charging inequality')
    return dict(vertices=sorted(cuts|final), cuts=len(cuts), dual=len(final),
                cap=cap, radius=radius, width=width, scale=scale, charges=sizes)


def solve(n, arcs, cover=None, *, adaptive=False):
    """Return a certified set meeting every negative directed cycle.

    Use adaptive=True for the size-dependent growth rule in the joint
    paper. The original fixed growth rule remains the default for replays.
    """
    arcs = list(arcs)
    _check(n, arcs)
    if cover is None:
        x,d = fractional(n,arcs)
    else:
        x,d = cover
        x = list(x)
        if not isinstance(d,int) or d<1 or any(not isinstance(t,int) for t in x):
            raise ValueError('integer numerators and positive denominator required')
        best = least_mass(n,arcs,x)
        if best is None:
            return dict(vertices=[], cap=0, mass='0')
        if best[0]<d:
            raise ValueError('missed a negative cycle')
    if not sum(x):
        return dict(vertices=[], cap=0, mass='0')
    owners, graph, q = stretch(n,arcs,x,d)
    trial = round_girth(len(owners),graph,q,adaptive=adaptive)
    cut = {owners[i] for i in trial['vertices']}
    smaller = _dual_cover(n,arcs)
    if len(smaller)<len(cut):
        cut = smaller
    return dict(vertices=sorted(cut), cap=min(n,trial['cap']),
                mass=str(Fraction(sum(x),d)), order=len(owners), girth=q)
