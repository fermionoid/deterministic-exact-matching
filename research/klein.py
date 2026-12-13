"""Perfect matchings with prescribed sums in (Z/2)^2, awaiting independent review.

Each side is numbered from 0. Edges are (row, column, label), with labels in
{0,1,2,3} combined by bitwise XOR. Parallel edges are allowed. See klein.md.
The structural bound is extremely large. On small inputs this implementation
uses an exact search parameterized by a transversal size, with no reliance
on the structural bound for its answers.
"""
from functools import reduce
from itertools import combinations, product
from operator import xor

from mod3 import _components, _matching
from mod4 import _large_packing, _shortest_odd


def _sum(values):
    return reduce(xor, values, 0)


def _arcs(n, edges, ref):
    col = {j: i for i, j, _ in ref}
    weights = {i: w for i, _, w in ref}
    adj = [[] for _ in range(n)]
    for i, j, w in edges:
        adj[i].append((col[j], w ^ weights[i], (i, j, w)))
    return adj


def _projection(adj, mask, removed=()):
    return [[(j, int(bool(w & mask)), e) for j, w, e in row if j not in removed]
            if i not in removed else [] for i, row in enumerate(adj)]


def _blocks(adj, deleted, mask):
    """Return the SCCs in topological order if all cycles off deleted have bit zero."""
    out = [{j for j, _, _ in row if j not in deleted} if i not in deleted else set()
           for i, row in enumerate(adj)]
    groups = [c for c in _components(out) if c[0] not in deleted]
    index = {v: k for k, s in enumerate(groups) for v in s}
    ext = [set() for _ in groups]
    indeg = [0]*len(groups)
    for k, group in enumerate(groups):
        queue = [group[0]]
        bit = {group[0]: 0}
        for v in queue:
            for u, gain, _ in adj[v]:
                if u in deleted:
                    continue
                h = index[u]
                if k != h:
                    if h not in ext[k]:
                        ext[k].add(h)
                        indeg[h] += 1
                    continue
                value = bit[v] ^ (gain & mask)
                if u not in bit:
                    bit[u] = value
                    queue.append(u)
                elif bit[u] != value:
                    return None
    order = [k for k, deg in enumerate(indeg) if not deg]
    for k in order:
        for h in ext[k]:
            indeg[h] -= 1
            if not indeg[h]:
                order.append(h)
    assert len(order) == len(groups)
    return [groups[k] for k in order]


def _internal(adj, group, incoming, outgoing, mask):
    """Return every sum of a block completion. The selected bit is already fixed."""
    rows = [v for v in group if v not in outgoing]
    columns = {v: i for i, v in enumerate(v for v in group if v not in incoming)}
    m = len(rows)
    edges = [(a, columns[j], g) for a, v in enumerate(rows)
             for j, g, _ in adj[v] if j in columns]
    first = {(i, j): (i, j, w) for i, j, w in edges}
    mate = _matching(m, first)
    if mate is None:
        return set()
    ref = [first[i, j] for i, j in enumerate(mate)]
    val = _sum(w for _, _, w in ref)
    other = 3 ^ mask
    if _blocks(_arcs(m, edges, ref), set(), other) is None:
        return {val, val ^ other}
    return {val}


def _table(adj, deleted, mask, blocks):
    """All cycle-packing sums, including zero, in the contracted graph."""
    states = {(frozenset(), 0)}
    for i in sorted(deleted):
        states = {(used | {j}, s ^ g) for used, s in states
                  for j, g, _ in adj[i] if j not in used}
    for block in blocks:
        here = set(block)
        exits = {v: [(j, g) for j, g, _ in adj[v] if j not in here] for v in block}
        sources = [v for v in block if exits[v]]
        nxt = set()
        cache = {}
        for used, s in states:
            incoming = used & here
            future = used - incoming
            for leave in combinations(sources, len(incoming)):
                key = incoming, leave
                if key not in cache:
                    cache[key] = _internal(adj, block, incoming, leave, mask)
                if not cache[key]:
                    continue
                for choice in product(*(exits[v] for v in leave)):
                    dest = {j for j, _ in choice}
                    if len(dest) == len(leave) and not future & dest:
                        h = s ^ _sum(g for _, g in choice)
                        nxt.update((future | dest, h ^ cost) for cost in cache[key])
        states = nxt
    return {s for used, s in states if used == deleted}


def _cutoff(n):
    # T_256(256), capped before any exponent could exceed log_2(n).
    value = 256
    for _ in range(256):
        if value >= n.bit_length():
            return None
        value = 1 << value
    return value


def _target(adj):
    """Test gain 3, after relabeling the three nonzero group elements."""
    n = len(adj)
    gains = {(i, j, g) for i, row in enumerate(adj) for j, g, _ in row}
    if any((i == j and g == 3) or (i != j and (j, i, g ^ 3) in gains)
           for i, j, g in gains):
        return True
    for bit in (1, 2):
        if _blocks(adj, set(), bit) is not None:
            return False
    # Safe shortcut: find a target cycle, or two disjoint complementary cycles.
    for bit in (1, 2):
        cyc = _shortest_odd(_projection(adj, bit), [1]*n)
        assert cyc
        delta = _sum(next(g for _, g, e in adj[edge[0]] if e == edge) for edge in cyc)
        if delta == 3:
            return True
        blocked = {v for v, _, _ in cyc}
        if _blocks(adj, blocked, bit ^ 3) is None:
            return True
    bound = _cutoff(n)
    if bound is not None and all(_large_packing(_projection(adj, bit), bound)
                                 for bit in (1, 2)):
        return True
    for size in range(1, n + 1):
        for choice in combinations(range(n), size):
            removed = set(choice)
            for bit in (1, 2):
                blocks = _blocks(adj, removed, bit)
                if blocks is not None:
                    return 3 in _table(adj, removed, bit, blocks)
    raise AssertionError("all vertices form a transversal")


def _validate(n, edges, target):
    if n < 0 or target not in range(4):
        raise ValueError("invalid part size or target label")
    result = []
    for i, j, w in edges:
        if i not in range(n) or j not in range(n) or w not in range(4):
            raise ValueError("invalid vertex or label")
        result.append((i, j, w))
    return result


def feasible(n, edges, target):
    """Decide whether a perfect matching with the target XOR exists."""
    edges = _validate(n, edges, target)
    first = {(i, j): (i, j, w) for i, j, w in edges}
    mate = _matching(n, first)
    if mate is None:
        return False
    ref = [first[i, j] for i, j in enumerate(mate)]
    d = target ^ _sum(w for _, _, w in ref)
    if d == 0:
        return True
    # Any permutation of the three nonzero elements is a group automorphism.
    relabel = [0, 1, 2, 3]
    relabel[d], relabel[3] = 3, d
    adj = _arcs(n, sorted(set(edges)), ref)
    return _target([[(j, relabel[g], e) for j, g, e in row] for row in adj])


def residues(n, edges):
    edges = list(edges)
    return {k for k in range(4) if feasible(n, edges, k)}


def find_matching(n, edges, target):
    edges = _validate(n, edges, target)
    if not feasible(n, edges, target):
        return None
    result = []
    remaining = list(range(n))
    for i in range(n):
        for a, b, w in edges:
            if a != i or b not in remaining:
                continue
            active = {v: j for j, v in enumerate(col for col in remaining if col != b)}
            rest = ((x-i-1, active[y], g) for x, y, g in edges if x > i and y in active)
            if feasible(n-i-1, rest, target ^ w):
                result.append((a, b, w))
                remaining.remove(b)
                target ^= w
                break
        else:
            raise AssertionError("no feasible extension found")
    assert target == 0
    return result
