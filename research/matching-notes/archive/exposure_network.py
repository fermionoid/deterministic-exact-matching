"""Directed representation of maximum exposures in exposure_flats.md, §1."""
from collections import deque

if __package__:
    from .unweighted import maximum
else:
    from unweighted import maximum


def network(shore):
    """Return sorted sources and predecessor tuples on the original A ∪ N IDs.

    The input is a feasible exposure.Shore. All matched vertices are included
    in rules, even those with no predecessor or no path from any source.
    """
    if shore.d < 0:
        raise ValueError("the shore has no feasible exposure")
    ports = shore.ports
    core = [v for v in range(shore.n) if v not in ports]
    index = {v: i for i, v in enumerate(core)}
    adj = [set() for _ in range(shore.n)]
    edges = []
    for u, v in shore.edges:
        if u == v or v in adj[u]:
            continue
        adj[u].add(v)
        adj[v].add(u)
        if u in index and v in index:
            edges.append((index[u], index[v]))

    # D consists of the vertices omitted by some maximum matching of H[C].
    size = len(maximum(len(core), edges))
    omitted = set()
    if 2 * size < len(core):
        for i, v in enumerate(core):
            kept = (e for e in edges if i not in e)
            if len(maximum(len(core), kept)) == size:
                omitted.add(v)

    # Each component of D supplies one row with neighbors in W = A ∪ N.
    rows = []
    W = set(ports)
    for root in core:
        if root not in omitted:
            continue
        omitted.remove(root)
        stack, component, neighbors = [root], {root}, set()
        while stack:
            v = stack.pop()
            neighbors.update(adj[v])
            for u in adj[v]:
                if u in omitted:
                    omitted.remove(u)
                    component.add(u)
                    stack.append(u)
        neighbors.difference_update(component)
        rows.append(tuple(sorted(neighbors)))
        W.update(neighbors)

    # Any row-saturating matching works. The d endpoints of a full linkage
    # to N leave every A vertex matched, even if the initial matching did not.
    vertices = sorted(W)
    t = len(rows)
    column = {v: t + i for i, v in enumerate(vertices)}
    incidence = [(i, column[v]) for i, row in enumerate(rows) for v in row]
    chosen = maximum(t + len(vertices), incidence)
    if len(chosen) != t or len(vertices) - t != shore.d:
        raise AssertionError("inconsistent Gallai–Edmonds decomposition")
    rules = {}
    for e in chosen:
        i, j = incidence[e]
        v = vertices[j - t]
        rules[v] = tuple(u for u in rows[i] if u != v)
    sources = tuple(v for v in vertices if v not in rules)
    return sources, dict(sorted(rules.items()))


def rank(sources, rules, points):
    """Maximum number of vertex-disjoint directed paths from sources to points.

    Each source and each endpoint can be used once. Paths of length zero are
    allowed. Duplicates do not change either set. Unknown points are ignored.
    """
    sources = set(sources)
    points = set(points)
    if not sources or not points:
        return 0
    vertices = sorted(sources.union(rules))
    entry = {v: 2 * i for i, v in enumerate(vertices)}
    start = 2 * len(vertices)
    end = start + 1
    # Split each vertex into entry and exit. All capacities are one.
    # The dicts store only arcs of positive residual capacity, in order.
    residual = [{} for _ in range(end + 1)]
    for v in vertices:
        i = entry[v]
        residual[i][i + 1] = None
        if v in sources:
            residual[start][i] = None
        if v in points:
            residual[i + 1][end] = None
        for u in rules.get(v, ()):
            if u != v and u in entry:
                residual[entry[u] + 1][i] = None

    value = 0
    while residual[start]:
        parent = [-1] * len(residual)
        parent[start] = start
        queue = deque([start])
        while queue and parent[end] == -1:
            u = queue.popleft()
            for v in residual[u]:
                if parent[v] == -1:
                    parent[v] = u
                    queue.append(v)
        if parent[end] == -1:
            break
        v = end
        while v != start:
            u = parent[v]
            del residual[u][v]
            residual[v][u] = None
            v = u
        value += 1
    return value


def _self_test():
    from itertools import combinations
    if __package__:
        from .exposure import Shore
    else:
        from exposure import Shore

    # The first path to 2 must be rerouted to permit the second path to 3.
    assert rank((0, 1), {2: (0, 1), 3: (0,)}, [2, 3]) == 2
    assert rank((1,), {2: (1, 3), 3: (2,)}, [1, 1, 3]) == 1
    assert rank((1, 2), {3: (1, 2), 4: (3,), 5: (3,)}, [4, 5]) == 1
    assert network(Shore(4, [(0, 2), (1, 3)], [2, 3])) == ((), {2: (), 3: ()})
    for shore in (
        Shore(0, [], []),
        Shore(4, [(0, 0), (1, 3)], range(4)),
        Shore(6, [(0, 1), (1, 2), (0, 3), (0, 4), (2, 5)], [3, 4, 5]),
        Shore(6, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (4, 1)], [3, 4, 5]),
    ):
        sources, rules = network(shore)
        assert len(sources) == shore.d
        ports = sorted(shore.ports)
        for k in range(len(ports) + 1):
            for subset in combinations(ports, k):
                assert (rank(sources, rules, subset) == k) == shore.independent(frozenset(subset))


if __name__ == "__main__":
    _self_test()
    print("exposure_network self-test passed")
