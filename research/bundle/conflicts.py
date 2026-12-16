"""Learn forbidden pairs at the cheapest exact layer. See conflicts.md.

Each bit represents a pair of initially compatible edges. Vertices,
previously proved exclusions and local improvements propagate in parallel.
A contradiction in a bit proves that pair cannot occur at a minimum.
"""
from itertools import combinations
from signed import bits


def longer_moves(edges, price, incident, width):
    """Losing sides of simple cycles with at most width branching vertices.

    Vertices of degree two are free. No vertex is repeated, so walking
    through a whole path of such vertices needs no extra guesses.
    """
    adj = [[] for _ in incident]
    for i, (a, b, _) in enumerate(edges):
        adj[a].append((b, i))
        adj[b].append((a, i))
    branch = [int(len(ns) > 2) for ns in adj]
    clauses = set()
    for start in range(len(adj)):
        stack = [(start, 1 << start, (), branch[start])]
        while stack:
            u, seen, path, cost = stack.pop()
            if cost > width:
                continue
            for v, e in adj[u]:
                if v == start:
                    if len(path) < 5 or len(path) % 2 == 0 or path[0] > e:
                        continue
                    cycle = path + (e,)
                    left, right = cycle[::2], cycle[1::2]
                    if sum(edges[i][2] for i in left) != sum(edges[i][2] for i in right):
                        continue
                    delta = sum(price[i] for i in left) - sum(price[i] for i in right)
                    if delta:
                        clauses.add(tuple(sorted(left if delta > 0 else right)))
                elif v > start and not seen & (1 << v):
                    stack.append((v, seen | (1 << v), path + (e,), cost + branch[v]))
    return sorted(clauses)


def _except_one(group, rows, out, live):
    """Add intersections of the other rows. Return the full intersection."""
    prefix = [live]
    for e in group:
        prefix.append(prefix[-1] & rows[e])
    suffix = live
    for pos in range(len(group) - 1, -1, -1):
        e = group[pos]
        out[e] |= prefix[pos] & suffix
        suffix &= rows[e]
    return prefix[-1]


def propagate(incident, bans, clauses):
    """Extend symmetric bans in place. No branching on completions."""
    m = len(bans)
    pairs = [(i, j) for i, j in combinations(range(m), 2) if j not in bans[i]]
    yes, no = [0] * m, [0] * m
    for k, (i, j) in enumerate(pairs):
        yes[i] |= 1 << k
        yes[j] |= 1 << k
    live = (1 << len(pairs)) - 1
    rounds = 0
    while live:
        rounds += 1
        old = yes[:], no[:]
        reject = 0
        for i, conflicts in enumerate(bans):
            active = yes[i] & live
            if active:
                for j in conflicts:
                    if j != i:
                        no[j] |= active
        for row in clauses:
            reject |= _except_one(row, yes, no, live)
        for row in incident:
            reject |= _except_one(row, no, yes, live)
        for i in range(m):
            reject |= yes[i] & no[i] & live
        for k in bits(reject):
            i, j = pairs[k]
            bans[i].add(j)
            bans[j].add(i)
        live &= ~reject
        if not reject and old == (yes, no):
            break
    return dict(pairs=len(pairs), learned=len(pairs)-live.bit_count(), rounds=rounds)


def strengthen(edges, price, incident, bans, width=6):
    """Include longer exchanges, then close under implication."""
    if not isinstance(width, int) or width < 0:
        raise ValueError('width must be a nonnegative integer')
    clauses = longer_moves(edges, price, incident, width)
    result = propagate(incident, bans, clauses)
    result.update(clauses=len(clauses), width=width)
    return result
