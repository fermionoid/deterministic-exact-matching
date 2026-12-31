"""Safe Cartesian products for every exposure size of an unweighted shore.

certified_boxes(exposure.Shore(...)) yields tuples of pairwise disjoint
nonempty frozensets of original port IDs. The empty tuple exposes no port.
Each transversal is feasible. The union covers exactly the feasible sets.
See certified_boxes.md for the certificate and the parameter bound.
"""
from functools import lru_cache
from itertools import combinations, product
from typing import NamedTuple

if __package__:
    from .exposure_network import network
    from .exposure_paths import traces
    from .unweighted import maximum
else:
    from exposure_network import network
    from exposure_paths import traces
    from unweighted import maximum


class _Slot(NamedTuple):
    color: int
    points: frozenset
    masks: tuple


def _pieces(shore, W):
    """H-W has the odd GE blocks and the even components of the PM part."""
    adj = [set() for _ in range(shore.n)]
    for u, v in shore.edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    left = set(range(shore.n)) - W
    blocks, even = [], []
    while left:
        component = [left.pop()]
        for v in component:
            fresh = adj[v] & left
            left -= fresh
            component.extend(fresh)
        if len(component) % 2:
            blocks.append(tuple(component))
        else:
            even.extend(component)
    return adj, blocks, tuple(even)


def _moduli(n, d):
    """Some modulus separates each union of at most floor(3d^3/2) tokens."""
    tokens = min(n, 3 * d**3 // 2)
    pairs = tokens * (tokens - 1) // 2
    limit = 2 * (pairs * n.bit_length() + 2)
    return range(d, min(n, limit) + 1)


def _slot_table(vertices, colors, masks, d):
    """Enumerate intersections of at most d trace supports within a color."""
    by_color = {}
    for v in sorted(vertices):
        if masks[v]:
            by_color.setdefault(colors[v], set()).add(v)
    table = {}
    for c, pool in by_color.items():
        supports = {}
        for v in pool:
            for mask in masks[v]:
                supports.setdefault(mask, set()).add(v)
        cuts = set(map(frozenset, supports.values()))
        front = seen = {frozenset(pool)}
        for _ in range(d):
            front = {A & B for A in front for B in cuts if not A.isdisjoint(B)} - seen
            if not front:
                break
            seen |= front
        slots = []
        for pts in sorted(seen, key=lambda X: (-len(X), sorted(X))):
            common = frozenset.intersection(*(masks[v] for v in pts))
            if common:
                slots.append(_Slot(c, pts, tuple(sorted(common))))
        if slots:
            table[c] = slots
    return table


def _selections(table, count, used=frozenset()):
    for keys in combinations(sorted(table.keys() - used), count):
        yield from product(*(table[c] for c in keys))


def _disjoint(slots):
    """One common trace mask at each endpoint, disjoint within this choice."""
    occupied = sum(1 << s.color for s in slots)
    options = [tuple(m for m in s.masks if m & occupied == 1 << s.color) for s in slots]
    options.sort(key=len)

    @lru_cache(None)
    def search(i, used):
        return i == len(options) or any(
            not used & m and search(i + 1, used | m) for m in options[i])

    return search(0, 0)


def _local_pm(adj, core, buckets, active):
    """Attach one demand vertex per bucket. Only F-buckets may pair up."""
    n = len(core)
    if active and n < len(buckets):
        return False
    edges = [(i, j) for i, u in enumerate(core)
             for j, v in enumerate(core) if j < i and v in adj[u]]
    for i, bucket in enumerate(buckets):
        edges.extend((n + i, j) for j, u in enumerate(core)
                     if not adj[u].isdisjoint(bucket))
        if not active:
            for j, other in enumerate(buckets[:i]):
                if any(not adj[u].isdisjoint(other) for u in bucket):
                    edges.append((n + i, n + j))
    return 2 * len(maximum(n + len(buckets), edges)) == n + len(buckets)


def _layouts(budget, sizes):
    """Spend two units per F pair and t-1 per active group of t points."""
    yield budget, ()
    if sizes:
        for t in range(3, min(budget + 1, sizes[0]) + 1, 2):
            for f, tail in _layouts(budget - t + 1, [min(t, s) for s in sizes[1:]]):
                yield f, (t,) + tail


def _certifier(adj, blocks, even, d, aux):
    sizes = sorted((len(B) for B in blocks if len(B) >= 3), reverse=True)

    @lru_cache(None)
    def fill(pts):
        return _local_pm(adj, even, pts, False)

    @lru_cache(None)
    def owners(pts):
        return tuple(i for i, B in enumerate(blocks) if _local_pm(adj, B, pts, True))

    def finish(stable, groups, remaining, used):
        if not remaining:
            # The omitted member of each active group is its representative.
            # All other members must occur in this choice of a full basis.
            choices = [tuple(combinations(group, len(group) - 1)) for group in groups]
            return all(_disjoint(stable + sum(kept, ())) for kept in product(*choices))
        t = remaining[0]
        for group in _selections(aux, t, used):
            if groups and len(groups[-1]) == t and groups[-1][0].color > group[0].color:
                continue
            expanded = groups + (group,)
            k = len(expanded)
            links = [(j, k + i) for j, G in enumerate(expanded)
                     for i in owners(tuple(s.points for s in G))]
            if len(maximum(k + len(blocks), links)) != k:
                continue
            if finish(stable, expanded, remaining[1:], used | {s.color for s in group}):
                return True
        return False

    def accepted(slots):
        used = {s.color for s in slots}
        for f, layout in _layouts(d - len(slots), sizes):
            if sum(layout) + f > len(aux.keys() - used):
                continue
            for F in _selections(aux, f, used):
                if fill(tuple(s.points for s in F)):
                    if finish(slots + F, (), layout, used | {s.color for s in F}):
                        return True
        return False

    return accepted


def certified_boxes(S):
    """Yield tuples of disjoint port sets of one exposure.Shore, all sizes.

    There may be overlap between different boxes. For any emitted tuple
    choose one point per set, then S.complete(frozenset(chosen)) recovers
    an internal matching as original edge IDs.
    """
    d = S.d
    if d < 0:
        return
    if d % 2:
        singles = frozenset(v for v in S.ports if S.complete(frozenset([v])) is not None)
        if singles:
            yield (singles,)
    elif S.complete(frozenset()) is not None:
        yield ()
    if d < 2:
        return
    sources, rules = network(S)
    W = frozenset(sources) | rules.keys()
    adj, blocks, even = _pieces(S, W)
    records = traces(sources, rules, W)
    emitted = set()
    for modulus in _moduli(len(W), d):
        colors = {v: i % modulus for i, v in enumerate(sorted(W))}
        masks = {v: frozenset(sum(1 << c for c in {colors[u] for u in R})
                              for R in records[v]) for v in W}
        actual = _slot_table(S.ports, colors, masks, d)
        aux = _slot_table(W, colors, masks, d)
        accepted = _certifier(adj, blocks, even, d, aux)
        for h in range(d, 1, -2):
            for slots in _selections(actual, h):
                box = tuple(sorted((s.points for s in slots), key=min))
                if box in emitted:
                    continue
                if accepted(slots):
                    emitted.add(box)
                    yield box
