"""Section 99.1. All costs and ordinary exits of one assigned block.

The core consists of the odd groups and their incident edges. In
particular even a blue O-O edge belongs to the interface problem.
The only vertices that may be left exposed are in O, never P or Q.
"""
from functools import lru_cache

if __package__:
    from .certified_boxes import certified_boxes
    from .exposure import Shore
    from .odd_layers import solve
else:
    from certified_boxes import certified_boxes
    from exposure import Shore
    from odd_layers import solve


def _interface(edges, ids, Z, Q, buckets):
    """Solve on Z, the Q rows and one vertex per internal bucket."""
    order = sorted(Z) + sorted(Q)
    index = {v: i for i, v in enumerate(order)}
    n = len(order) + len(buckets)
    if n % 2:
        return {}
    for i, bucket in enumerate(buckets, len(order)):
        index.update((v, i) for v in bucket)
    local, original = [], []
    for e in ids:
        u, v, c = edges[e]
        if u in index and v in index and index[u] != index[v]:
            local.append((index[u], index[v], c))
            original.append(e)
    cells = [(int(v >= len(Z)), (v,)) for v in range(n)]
    return {c: tuple(original[i] for i in choice)
            for c, choice in solve(n, local, cells).items()}


def tables(edges, block, P, Q):
    """Yield (cost, slots, restore) for all locally attainable choices.

    edges contains the block's internal (u,v,redbit) triples and the
    assigned free row edges, with arbitrary integer IDs and no loops.
    block = (O, groups, Z). Each P row can enter the odd groups only,
    each Q row can enter O or Z only. Both balanced and ordinary blocks
    are supported. Parallel edges retain their original local indices.

    slots is a tuple of disjoint frozensets of ordinary vertex IDs. For
    any frozenset S choosing one ID from every slot and no other IDs,
    restore(S) returns edge indices matching exactly the complement of S.
    """
    edges = tuple(edges)
    O, groups, Z = block
    owner = {v: i for i, group in enumerate(groups) for v in group}
    vertices = sorted(O | P | owner.keys())
    index = {v: i for i, v in enumerate(vertices)}
    core, rest = [], []
    for e, (u, v, c) in enumerate(edges):
        if u == v or c not in (0, 1):
            raise ValueError("expected loopless red/blue edges")
        if u in owner or v in owner:
            if (c or u not in index or v not in index or
                    u in owner and v in owner and owner[u] != owner[v]):
                raise ValueError("invalid odd-group edge")
            core.append(e)
        else:
            if (not (u in O or u in Z or u in Q) or
                    not (v in O or v in Z or v in Q) or
                    u in Q and v in Q or
                    c and (u in Q or v in Q or u in Z and v in Z)):
                raise ValueError("invalid interface edge")
            rest.append(e)

    shore = Shore(len(vertices),
                  ((index[edges[e][0]], index[edges[e][1]]) for e in core),
                  (index[v] for v in O))

    @lru_cache(None)
    def interface(buckets):
        return _interface(edges, rest, Z, Q, buckets)

    def recovery(slots, fixed):
        # All selected bucket endpoints must be removed from the core.
        used = frozenset(index[v] for e in fixed for v in edges[e][:2] if v in O)

        def restore(S):
            if len(S) != len(slots) or any(len(S & U) != 1 for U in slots):
                raise ValueError("expected exactly one ordinary exit per slot")
            fill = shore.complete(used.union(index[v] for v in S))
            if fill is None:
                raise AssertionError("certified core exposure failed to lift")
            return tuple(core[i] for i in fill) + fixed

        return restore

    seen = set()
    for certified in certified_boxes(shore):
        box = tuple(frozenset(vertices[i] for i in group) for group in certified)
        # Assign each exposed core position either to an ordinary exit
        # or to the interface matching. Never give one position both roles.
        for mask in range(1 << len(box)):
            inside = tuple(U for i, U in enumerate(box) if mask >> i & 1)
            if (len(inside) + len(Q) + len(Z)) % 2:
                continue
            slots = tuple(U for i, U in enumerate(box) if not mask >> i & 1)
            for cost, fixed in interface(inside).items():
                key = (cost, slots)
                if key in seen:
                    continue
                seen.add(key)
                yield cost, slots, recovery(slots, fixed)
