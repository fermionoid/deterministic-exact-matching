"""Check the barrier tree by direct PM enumeration and joins on original IDs."""
from collections import Counter
from itertools import combinations
from random import Random

if __package__:
    from .barrier_tree import pieces
else:
    from barrier_tree import pieces


def _matchings(adj, vertices):
    if not vertices:
        yield frozenset()
        return
    x = min(vertices)
    live = vertices - {x}
    for y, e in adj[x]:
        if y in live:
            for tail in _matchings(adj, live - {y}):
                yield tail | {e}


def _connected(adj):
    seen = {0}
    while True:
        more = {v for u in seen for v, _ in adj[u]} - seen
        if not more:
            return len(seen) == len(adj)
        seen.update(more)


def _bipartite(adj):
    """Delete a color class and test both classes for internal edges."""
    k = len(adj)
    for rest in combinations(range(1, k), k // 2 - 1):
        side = {0, *rest}
        if all((x in side) != (y in side) for x in range(k) for y, _ in adj[x]):
            return True
    return False


def _adjacency(n, E):
    adj = [[] for _ in range(n)]
    for e, (x, y, _) in enumerate(E):
        adj[x].append((y, e))
        adj[y].append((x, e))
    return adj


def _joins(tree, local, root):
    """Join two incident bags only when they choose the very same cut edge."""
    parent = {root: None}
    order = [root]
    for i in order:
        for j in tree[i]:
            if j != parent[i]:
                assert j not in parent
                parent[j] = i
                order.append(j)
    assert len(order) == len(tree)
    tables = {}
    for i in reversed(order):
        table = {}
        for M in local[i]:
            current = {M}
            out = None
            for j, cut in tree[i].items():
                shared = M & cut
                assert len(shared) == 1
                key = next(iter(shared))
                if j == parent[i]:
                    out = key
                else:
                    alternatives = tables[j][key]
                    current = {A | B for A in current for B in alternatives}
            table.setdefault(out, set()).update(current)
        tables[i] = table
    return tables[root][None]


def verify(n, E, stats):
    V = frozenset(range(n))
    adj = _adjacency(n, E)
    if not _connected(adj):
        return False
    truth = set(_matchings(adj, V))
    if not truth or len(set().union(*truth)) != len(E):
        return False

    bags = pieces(n, E)
    locations, local = {}, []
    tree = [dict() for _ in bags]
    appearances = Counter()
    for i, (kind, clusters, ids) in enumerate(bags):
        assert isinstance(clusters, tuple) and len(clusters) % 2 == 0
        owner = {}
        for j, C in enumerate(clusters):
            assert isinstance(C, frozenset) and len(C) % 2 == 1
            assert not C.intersection(owner)
            assert C not in locations
            locations[C] = i
            owner.update(dict.fromkeys(C, j))
        assert set(owner) == V
        expected = tuple(e for e, (x, y, _) in enumerate(E) if owner[x] != owner[y])
        assert ids == expected
        appearances.update(ids)
        vertices = frozenset(range(len(clusters)))
        sub = [[] for _ in vertices]
        for e in ids:
            x, y, _ = E[e]
            a, b = owner[x], owner[y]
            sub[a].append((b, e))
            sub[b].append((a, e))
        assert _connected(sub)
        matches = set(_matchings(sub, vertices))
        assert matches and matches == {M.intersection(ids) for M in truth}
        assert set().union(*matches) == set(ids)
        if _bipartite(sub):
            assert kind == "bipartite"
        else:
            assert kind == "bicritical"
            for a, b in combinations(vertices, 2):
                assert next(_matchings(sub, vertices - {a, b}), None) is not None
        stats[kind] += 1
        local.append(matches)
    assert all(frozenset([v]) in locations for v in V)
    assert set(appearances) == set(range(len(E)))
    stats["longest edge trace"] = max(stats["longest edge trace"], max(appearances.values()))
    for C, i in locations.items():
        if len(C) == 1:
            continue
        j = locations[V - C]
        assert i != j and j not in tree[i]
        cut = frozenset(e for e, (x, y, _) in enumerate(E) if (x in C) != (y in C))
        assert cut == set(bags[i][2]).intersection(bags[j][2])
        assert all(len(M & cut) == 1 for M in truth)
        tree[i][j] = cut
    assert sum(map(len, tree)) == 2 * (len(bags) - 1)
    for root in {0, len(bags) - 1}:
        assert _joins(tree, local, root) == truth
    stats["graphs"] += 1
    stats["nontrivial trees"] += int(len(bags) > 1)
    stats["max nodes"] = max(stats["max nodes"], len(bags))
    stats["original PMs"] += len(truth)
    stats["graphs with parallel edges"] += int(
        len({tuple(sorted((u, v))) for u, v, c in E}) < len(E))
    return True


def _chain(steps):
    """Replace a vertex with two connectors and a triangle, then repeat."""
    n = 4
    edges = list(combinations(range(n), 2))
    for _ in range(steps):
        x = n - 1
        tri = range(n + 1, n + 4)
        new = list(combinations(tri, 2))
        for a, b in edges:
            if b == x:
                new.extend([(a, x), (a, n)])
            else:
                new.append((a, b))
        new.extend((a, b) for a in (x, n) for b in tri)
        edges = new
        n += 4
    return n, [(a, b, j % 2) for j, (a, b) in enumerate(edges)]


def main():
    if not __debug__:
        raise RuntimeError("The checks need assertions enabled")
    stats = Counter()
    for n in (2, 4, 6):
        pool = [(x, y, (x + y) % 2) for x, y in combinations(range(n), 2)]
        for k in range(n - 1, len(pool) + 1):
            for E in combinations(pool, k):
                verify(n, E, stats)
    stats["exhaustive graphs"] = stats["graphs"]

    for depth in (1, 2, 3):
        n, E = _chain(depth)
        assert verify(n, E, stats)
        # Original IDs distinguish parallel edges of different and equal cost.
        x, y, c = E[-1]
        E += [(y, x, 1 - c), (x, y, c)]
        assert verify(n, E, stats)
    # One barrier with three distinct nonsingleton odd shores.
    E = [(x, y, 0) for x in range(3) for y in range(3, 12)]
    E += [(a, b, 1) for z in (3, 6, 9) for a, b in combinations(range(z, z + 3), 2)]
    assert verify(12, E, stats)
    rng = Random(102331)
    for n in (8, 10, 12):
        for _ in range(100):
            E = []
            for _ in range(rng.randint(2, 5)):
                perm = list(range(n))
                rng.shuffle(perm)
                E.extend((x, y, rng.randrange(2)) for x, y in zip(perm[::2], perm[1::2]))
            rng.shuffle(E)
            verify(n, E, stats)
    assert stats["max nodes"] >= 4 and stats["longest edge trace"] >= 3
    assert stats["graphs with parallel edges"] and stats["nontrivial trees"]
    print(stats)


if __name__ == "__main__":
    main()
