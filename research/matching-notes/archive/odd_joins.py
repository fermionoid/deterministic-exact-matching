"""Weighted T-join with a prescribed residue modulo an odd prime power.
Python 3.10+. Input parameter p is promised prime. See odd_joins.md.
"""
from collections import Counter
from fractions import Fraction

from dyadic_joins import (bits, compact_graph, graph_space, combine, condition,
                          forms, words)


def split_basis(basis, mask):
    """Return a transversal and the kernel of a binary coordinate projection."""
    trans, ker = [], basis
    for i in bits(mask):
        pivot = next((b for b in ker if (b >> i) & 1), 0)
        if pivot:
            trans.append(pivot)
            ker = condition(0, ker, 1 << i, 0)[1]
    return tuple(trans), ker


def initial_subgraph(n, ends, basis, units):
    """Keep all variable units plus a spanning forest of other variable edges.
    Zero-weight edges may stay in this forest. Their contraction gives the
    projected construction if the forest is chosen zero-weight edges first.
    """
    parent = list(range(n))

    def root(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    free = 0
    for b in basis:
        free |= b
    keep = units
    for i in bits(free & ~units):
        u, v = map(root, ends[i])
        if u != v:
            parent[u] = v
            keep |= 1 << i
    return keep


def short_cycle(n, ends, keep, units, limit):
    """One physical cycle with <= limit distinct column classes.

    In a loop or a degree-two chain, all coordinates agree on the cycle
    space. Giving only one occurrence of a class length one can only reduce
    the rank cost used in the proof. Search directly on physical vertices.
    """
    labels = list(bits(keep))
    g = [ends[i] for i in labels]
    _, basis = graph_space(n, g, 0)
    if not basis:
        return 0
    seen, arcs = set(), []
    for i, col in zip(labels, forms(basis, len(g))):
        if not col:  # bridge
            continue
        u, v = ends[i]
        toll, mark = int(col not in seen), (units >> i) & 1
        seen.add(col)
        if u == v:
            return 1 << i
        arcs.append((i, u, v, toll, mark))
    # Any suitable cycle contains one marked edge. For each possible last
    # marked edge, find a walk of minimum marks, with a toll budget. Use
    # the number of edges as tie breaker to avoid repeated vertices.
    for last, source, dest, a0, m0 in arcs:
        if not m0:
            continue
        paths = {(source, a0): (1, 1, 1 << last)}
        for _ in range(n - 1):
            nxt = paths.copy()
            for i, x, y, a, mark in arcs:
                if i == last:
                    continue
                for u, v in ((x, y), (y, x)):
                    for t in range(a0, limit - a + 1):
                        if (u, t) not in paths:
                            continue
                        count, length, mask = paths[(u, t)]
                        if count + mark > 24 * limit:
                            continue
                        key = (v, t + a)
                        candidate = (count + mark, length + 1, mask ^ (1 << i))
                        if key not in nxt or candidate < nxt[key]:
                            nxt[key] = candidate
            possible = [value for (v, t), value in nxt.items() if v == dest]
            if possible:
                # Earliest feasible walk is simple since all tolls and
                # marks are nonnegative.
                return min(possible)[2]
            if paths == nxt:
                break
            paths = nxt
    return 0


def packing(n, ends, basis, units, d, q):
    if d < 4 * (q - 1):
        return None
    keep = initial_subgraph(n, ends, basis, units)
    limit = 2 * (2 * d + 1).bit_length() + 4
    cycles = []
    for _ in range(4 * (q - 1)):
        c = short_cycle(n, ends, keep, units, limit)
        if not c:
            assert d < 8 * (q - 1) * limit
            return None
        assert c & units and c & ~keep == 0 and (c & units).bit_count() <= 24 * limit
        cycles.append(c)
        keep ^= c
    return cycles


def change(mask, off, cost):
    return sum(-cost[i] if (off >> i) & 1 else cost[i] for i in bits(mask))


def unit_probability(mask, off, basis, cost, p):
    piv = {}
    for b in basis:
        v = b & mask
        while v:
            j = v.bit_length() - 1
            if j not in piv:
                piv[j] = v
                break
            v ^= piv[j]
    good = sum(change(mask, x, cost) % p != 0
               for x in words(off & mask, tuple(piv.values())))
    return Fraction(good, 1 << len(piv))


def two_flips(mask, ends, basis):
    """Lift two cycles meeting exactly once inside mask. No limits outside."""
    free = 0
    for b in basis:
        free |= b
    parent = {}
    def root(u):
        while u in parent:
            if parent[u] in parent:
                parent[u] = parent[parent[u]]
            u = parent[u]
        return u
    for j in bits(free & ~mask):
        u, v = map(root, ends[j])
        if u != v:
            parent[u] = v

    # Contract away all other variable edges. One residual augmentation
    # after the first path suffices. Keep directed use of undirected edges.
    e = next(bits(mask))
    source, dest = map(root, ends[e])
    adj = {}
    for j in bits(mask ^ (1 << e)):
        u, v = map(root, ends[j])
        if u != v:
            adj.setdefault(u, []).append((v,j,1))
            adj.setdefault(v, []).append((u,j,-1))
    flow = {}

    def path(splitting):
        todo, previous = [source], {source: None}
        for u in todo:
            if dest in previous:
                break
            for v, j, direction in adj.get(u, ()):
                used = flow.get(j,0) == direction
                if v not in previous and used == splitting:
                    previous[v] = (u, j, direction)
                    todo.append(v)
        v, x = dest, 1 << e
        assert dest in previous
        while v != source:
            u, j, direction = previous[v]
            flow[j] = flow.get(j,0) + (-1 if splitting else 1) * direction
            x ^= 1 << j
            v = u
        return x

    path(False)
    path(False)
    a, b = path(True), path(True)
    assert (a & b) == 1 << e
    piv = {}
    for row in basis:
        while row & mask:
            k = (row & mask).bit_length() - 1
            if k not in piv:
                piv[k] = row
                break
            row ^= piv[k]
    def lift(x):
        w = 0
        while x:
            row = piv[x.bit_length() - 1]
            x ^= row & mask
            w ^= row
        return w
    return lift(a), lift(b)


def protecting_basis(masks, ends, basis):
    """Use a basis ending in the directions certifying all marked increments."""
    piv = {}
    def add(row):
        while row:
            k = row.bit_length() - 1
            if k not in piv:
                piv[k] = row
                return True
            row ^= piv[k]
        return False
    keep = []
    for m in masks:
        for row in two_flips(m, ends, basis):
            if add(row):
                keep.append(row)
    others = [b for b in basis if add(b)]
    assert len(others)+len(keep) == len(basis)
    return tuple(others+keep), len(others)


def good_base(cycles, off, basis, units, cost, p, ends=None):
    want = (len(cycles) + 3) // 4
    masks = [c & units for c in cycles]
    if sum(change(m, off, cost) % p != 0 for m in masks) >= want:
        return off
    # The expected count on a subset alone can be sufficient. Try cheap
    # projections first, stopping before any high-dimensional large circle
    # as soon as the integer lower bound ceil(expectation) reaches want.
    active = []
    expected = Fraction()
    ordered = sorted(masks, key=int.bit_count)
    stop = len(basis)
    protected = []
    for j, m in enumerate(ordered):
        # Just enough hard circles to push the lower bound over want-1.
        count = int(4 * (want - 1 - expected)) + 1
        if m.bit_count() > 14 and ends is not None and 1 <= count <= 8:
            protected = ordered[j:j+count]
            basis, stop = protecting_basis(protected, ends, basis)
            expected += Fraction(count,4)
            break
        active.append(m)
        expected += unit_probability(m, off, basis, cost, p)
        if expected > want - 1:
            break
    assert expected > want - 1
    for i, b in enumerate(basis):
        if i == stop:
            active.extend(protected)
        diff = Fraction()
        for mask in active:
            if mask & b:
                diff += unit_probability(mask, off ^ b, basis[i+1:], cost, p)
                diff -= unit_probability(mask, off, basis[i+1:], cost, p)
        if diff > 0:
            off ^= b
    assert sum(change(m, off, cost) % p != 0 for m in active) >= want
    return off


def flip(cycles, off, cost, t, mod):
    needed = (t - sum(cost[i] for i in bits(off))) % mod
    paths = {0: 0}
    for c in cycles:
        delta = change(c, off, cost)
        for r, x in tuple(paths.items()):
            paths.setdefault((r + delta) % mod, x ^ c)
        if needed in paths:
            return off ^ paths[needed]
    raise AssertionError("subset sums failed to cover the group")


def solve(n, edges, target, rem, q, p, stats=None):
    """Return a physical edge mask or None, given a promised odd prime p.

    target is a vertex mask. q must be a nonnegative power of p.
    """
    if p < 3 or not (p & 1) or q < 1:
        raise ValueError("odd prime and positive modulus required")
    a = q
    while a % p == 0:
        a //= p
    if a != 1:
        raise ValueError("expected a power of p")
    compact = compact_graph(n, edges, target)
    if compact is None:
        return None
    n, edges, target = compact
    ends = [(u, v) for u, v, w in edges]
    costs = tuple(w for u, v, w in edges)
    space = graph_space(n, ends, target)
    if space is None:
        return None
    stats = Counter() if stats is None else stats

    def inc(k):
        stats[k] = stats.get(k, 0) + 1

    def visit(off, basis, cost, t, mod):
        inc("nodes")
        if mod == 1:
            return off
        cost, t = combine(off, basis, cost, t, mod)
        if not any(cost):
            return off if t == 0 else None
        units = sum(1 << j for j, w in enumerate(cost) if w % p)
        trans, ker = split_basis(basis, units)
        d = len(trans)
        assert units.bit_count() <= 3 * d
        cycles = packing(n, ends, basis, units, d, mod)
        if cycles:
            inc("pack")
            x = good_base(cycles, off, basis, units, cost, p, ends)
            return flip(cycles, x, cost, t, mod)
        inc("small" if units else "divide")
        cc = tuple(0 if w % p else w // p for w in cost)
        for x in words(off, trans):
            z = (t - sum(cost[i] for i in bits(x & units))) % mod
            if not z % p:
                yield x, ker, cc, z // p, mod // p
        return None

    answer = None
    stack = [visit(*space, costs, rem, q)]
    while stack:
        try:
            state = next(stack[-1])
        except StopIteration as out:
            stack.pop()
            if out.value is not None:
                answer = out.value
                break
        else:
            stack.append(visit(*state))
    if answer is not None:
        actual = 0
        for i in bits(answer):
            u, v = ends[i]
            actual ^= (1 << u) ^ (1 << v)
        if actual != target or (sum(costs[i] for i in bits(answer)) - rem) % q:
            raise AssertionError("bad witness")
    return answer
