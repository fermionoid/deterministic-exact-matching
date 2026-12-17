"""Two-root continuous blossom search from Section 71.1, in doubled units."""


def dual(n, E, M):
    """Return (2*y, 2*z, W) for minimum-cost perfect matching from M.

    Vertices are 0..n-1. E has undirected (u, v, nonnegative integer cost)
    entries. Loops are ignored, parallel edges keep their original indices.
    M consists of zero-cost edge IDs and must leave exactly two vertices free.
    The graph must have a perfect matching. Invalid inputs raise ValueError.

    The vertex prices are a list. Positive blossom prices are keyed by
    frozensets of vertices. W is a sorted tuple of original edge IDs and
    differs from M by one augmenting path. With cost int(e not in M) it is
    a nearest perfect matching. Edge IDs break simultaneous-event ties.

    Each event takes O(n+|E|) work. Total O(n*(n+|E|)) integer operations
    and O(n**2+|E|) space, including the explicit blossom sets.
    """
    if not isinstance(n, int) or n < 2 or n % 2:
        raise ValueError("expected a positive even vertex count")
    E, M = tuple(E), tuple(M)
    for u, v, w in E:
        if not (isinstance(u, int) and 0 <= u < n and
                isinstance(v, int) and 0 <= v < n and
                isinstance(w, int) and w >= 0):
            raise ValueError("invalid vertex or nonnegative integer cost")
    matched = [-1] * n
    for e in M:
        if not isinstance(e, int) or not 0 <= e < len(E):
            raise ValueError("invalid matching edge index")
        u, v, w = E[e]
        if u == v or matched[u] >= 0 or matched[v] >= 0 or w:
            raise ValueError("M must be a matching of zero-cost nonloop edges")
        matched[u] = matched[v] = e
    roots = [v for v in range(n) if matched[v] < 0]
    if len(roots) != 2:
        raise ValueError("M must leave exactly two free vertices")

    # Singletons have IDs 0..n-1, subsequent IDs denote contracted blossoms.
    # parent and link describe the current forest on top-level nodes.
    top = list(range(n))
    parent, link, rate = [-1] * n, [-1] * n, [0] * n
    for root in roots:
        rate[root] = 1
    members = [frozenset((v,)) for v in range(n)]
    rings = []
    y, z = [0] * n, []
    # For edges between distinct top nodes the dual side is h[u]+h[v].
    # Internal edges never become external again before final expansion.
    h = [0] * n

    def other(e, x):
        u, v, _ = E[e]
        return v if x == u else u

    def ancestors(node):
        chain = []
        while node >= 0:
            chain.append(node)
            node = parent[node]
        return chain

    def contract(left, right, bridge):
        # Both chains run up to the same root. The two arms meet at an
        # outer node. ring[j] joins children j and j+1, cyclically.
        seen = set(left)
        b = next(j for j, x in enumerate(right) if x in seen)
        base = right[b]
        a = left.index(base)
        children = left[:a + 1][::-1] + right[:b]
        ring = ([link[x] for x in reversed(left[:a])] + [bridge] +
                [link[x] for x in right[:b]])
        node = len(members)
        block = frozenset().union(*(members[x] for x in children))
        members.append(block)
        rings.append((children, ring))
        z.append(0)
        parent.append(parent[base])
        link.append(link[base])
        rate.append(1)
        for v in block:
            top[v] = node
        inside = set(children)
        for child in children:
            rate[child] = 0
        for x in range(node):
            if parent[x] in inside:
                parent[x] = node

    def expand(left, right, bridge):
        # Flip the path in the contracted forest.
        chosen = {e for e in M if top[E[e][0]] != top[E[e][1]]}
        chosen.add(bridge)
        chosen.symmetric_difference_update(link[x] for x in left[:-1] + right[:-1])
        covered = {v for e in chosen for v in E[e][:2]}
        # At each step exactly one vertex of this blossom is already
        # covered from outside. Pair the other children around its ring.
        for j in reversed(range(len(rings))):
            children, ring = rings[j]
            exposed = next(v for v in members[n + j] if v in covered)
            gap = next(i for i, x in enumerate(children) if exposed in members[x])
            for offset in range(1, len(ring), 2):
                e = ring[(gap + offset) % len(ring)]
                chosen.add(e)
                covered.update(E[e][:2])

        # Follow only the augmenting component, retaining M everywhere else.
        # Any additional alternating cycle could only have zero cost.
        incident = [-1] * n
        for e in chosen:
            u, v, _ = E[e]
            incident[u] = incident[v] = e
        result = set(M)
        x = roots[0]
        while True:
            e = incident[x]
            result.add(e)
            x = other(e, x)
            e = matched[x]
            if e < 0:
                break
            result.remove(e)
            x = other(e, x)
        return tuple(sorted(result))

    while True:
        step, event = None, None
        for e, (u, v, w) in enumerate(E):
            a, b = top[u], top[v]
            speed = rate[a] + rate[b]
            if a == b or speed <= 0:
                continue
            # An outer-to-unmarked event always occurs at even doubled
            # time. Thus all marked h values have the parity of that time,
            # and two outer endpoints have even doubled slack.
            slack = 2 * w - h[u] - h[v]
            assert slack >= 0 and slack % speed == 0
            delay = slack // speed
            if step is None or delay < step:
                step, event = delay, e
                if not step:
                    break
        if event is None:
            raise ValueError("graph has no perfect matching")

        if step:
            for v in range(n):
                increment = rate[top[v]] * step
                h[v] += increment
                if top[v] == v:
                    y[v] += increment
            for j in range(len(z)):
                if rate[n + j] == 1:
                    z[j] += step

        u, v, _ = E[event]
        a, b = top[u], top[v]
        if rate[b] > rate[a]:
            a, b = b, a
        if not rate[b]:
            # The newly found inner point has its mate still unmarked.
            mate_edge = matched[b]
            c = other(mate_edge, b)
            parent[b], link[b], rate[b] = a, event, -1
            parent[c], link[c], rate[c] = b, mate_edge, 1
            continue
        left, right = ancestors(a), ancestors(b)
        if left[-1] != right[-1]:
            W = expand(left, right, event)
            return y, {members[n + j]: w for j, w in enumerate(z) if w}, W
        contract(left, right, event)
