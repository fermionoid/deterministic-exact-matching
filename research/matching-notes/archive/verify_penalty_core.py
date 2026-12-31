"""Independent subset checks of the Section 100 penalty decomposition.

Only decompose uses NetworkX. The oracles here directly recurse over
arbitrary matchings, without relying on the kernel's internal choices.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

if __package__:
    from .penalty_core import decompose
else:
    from penalty_core import decompose


def _score(vertices, edges, perfect=False):
    """Maximize (sum of weights, size), or return None if infeasible."""
    adj = {x: [] for x in vertices}
    for u, v, c in edges:
        if u != v and u in adj and v in adj:
            adj[u].append((v, c))
            adj[v].append((u, c))

    @lru_cache(None)
    def search(live):
        if not live:
            return 0, 0
        x = min(live)
        rest = live - {x}
        best = None if perfect else search(rest)
        for v, w in adj[x]:
            if v in rest:
                tail = search(rest - {v})
                if tail is not None:
                    option = tail[0] + w, tail[1] + 1
                    if best is None or option > best:
                        best = option
        return best

    return search


def _components(V, edges):
    parts = [{x} for x in V]
    for u, v, _ in edges:
        A = next(B for B in parts if u in B)
        B = next(B for B in parts if v in B)
        if A is not B:
            A.update(B)
            parts.remove(B)
    return set(map(frozenset, parts))


def _covers(groups, pool, blue):
    """Injection of the groups to incident vertices of the same count."""
    if not groups:
        return not pool
    return any(any((u, v) in blue for u in groups[0]) and
               _covers(groups[1:], pool - {v}, blue) for v in pool)


def _ordinary(triple, balanced, blue, pm_blue, stats):
    O, groups, Z = triple
    assert isinstance(O, frozenset) and isinstance(Z, frozenset)
    assert isinstance(groups, tuple) and all(isinstance(A, frozenset) for A in groups)
    assert len(O) == len(groups) + int(not balanced)
    assert pm_blue(Z) is not None
    if balanced:
        assert _covers(groups, O, blue)
    else:
        assert all(_covers(groups, O - {o}, blue) for o in O)
    stats["blocks with even remainder"] += int(bool(Z))
    stats["odd groups of size >= 3"] += sum(len(G) >= 3 for G in groups)


def verify(n, edges, stats):
    V = frozenset(range(n))
    data = decompose(n, edges)
    stats["graphs"] += 1
    full = _score(V, edges, perfect=True)(V)
    if full is None:
        assert data is None, (edges, data)
        stats["no PM"] += 1
        return
    assert set(data) == {"K", "U", "high", "pure", "blocks", "balanced"}
    K, U, high = data["K"], data["U"], data["high"]
    pure, blocks, balanced = data["pure"], data["blocks"], data["balanced"]
    assert isinstance(U, frozenset) and isinstance(high, frozenset)
    assert isinstance(pure, tuple) and isinstance(blocks, tuple)
    assert all(isinstance(C, frozenset) for C in pure)
    assert len(high) == len(pure)

    # The returned U must support some maximum-score, maximum-size witness.
    score = _score(V, [(u, v, 2 + w) for u, v, w in edges])
    best, count = score(V)
    red = best - 2 * count
    assert K == best - n >= full[0]
    assert len(U) == n - 2 * count + 2 * red <= 8 * K
    assert _score(U, [e for e in edges if e[2]])(U)[1] == red
    core = V - U
    assert score(core) == (len(core), len(core) // 2)
    assert _score(core, edges, perfect=True)(core) == (0, len(core) // 2)
    stats["K > maximum PM red"] += int(K > full[0])
    stats["positive sharp bound"] += int(K > 0 and len(U) == 8 * K)
    stats["mixed core and U"] += int(bool(core and U))
    stats["balanced nonempty"] += int(bool(balanced[0]))
    stats["pure components of size >= 3"] += sum(len(C) >= 3 for C in pure)

    # Infer prices from the returned partition, independently of which
    # optimal matching and which vertex reduction order were used.
    blue = {(u, v) for x, y, c in edges if not c and x != y
            for u, v in ((x, y), (y, x))}
    pm_blue = _score(V, [e for e in edges if not e[2]], perfect=True)
    assert _covers(pure, high, blue)
    y = {v: 1 for v in high}
    sizes = len(high)
    for C in pure:
        sizes += len(C)
        y.update(dict.fromkeys(C, -1))
    for i, triple in enumerate(blocks + (balanced,)):
        O, groups, Z = triple
        _ordinary(triple, i == len(blocks), blue, pm_blue, stats)
        sizes += len(O) + sum(map(len, groups)) + len(Z)
        y.update(dict.fromkeys(O, 0))
        y.update(dict.fromkeys(Z, -1))
        for group in groups:
            y.update(dict.fromkeys(group, -1))
    assert sizes == len(core) and set(y) == core
    remaining = [(a, b, c) for a, b, c in edges if a != b and a in core and b in core]
    residual = [(a, b, c - y[a] - y[b]) for a, b, c in remaining]
    assert all(c <= 2 for a, b, c in residual)
    opt = _score(core, residual)
    assert opt(core)[0] == -sum(y.values())
    assert all(opt(core - {v})[0] == opt(core)[0] for v in core)

    # Check factor-criticality and the one-hole optimum on the two
    # separate positive layers. Test every possible omitted vertex.
    layers = []
    for threshold in (1, 2):
        E = [(a, b, w - threshold + 1) for a, b, w in residual if w >= threshold]
        comps = _components(core, E)
        layers.append(comps)
        pm = _score(core, E, perfect=True)
        optimum = _score(core, E)
        for C in comps:
            assert len(C) % 2 == 1
            target = optimum(C)
            assert target[1] == len(C) // 2
            assert all(pm(C - {v}) == target for v in C)
            if threshold == 1:
                assert target[0] + sum(y[v] for v in C) == max(y[v] for v in C)
                assert len(C & high) <= 1
            elif len(C) > 1:
                assert not C & high and sum(y[v] == 0 for v in C) <= 1

    first, second = layers
    assert set(pure) == {C for C in first if max(y[v] for v in C) == -1}
    for C in pure:
        for a, b, w in remaining:
            if (a in C) != (b in C):
                assert not w and (a in high or b in high)
    negative = {C for C in second if all(y[v] == -1 for v in C)}
    for C in negative:
        assert all(pm_blue(C - {v}) is not None for v in C)
    for C in second - negative:
        assert pm_blue(frozenset(v for v in C if y[v] == -1)) is not None

    # Identify each actual block including its entire even remainder.
    todo = {C for C in first if max(y[v] for v in C) == 0}
    merged = frozenset().union(*(C - high for C in first if C & high))
    stats["merged balanced parts"] += int(sum(bool(C & high) and len(C) > 1
                                              for C in first) > 1)
    for i, (O, groups, Z) in enumerate(blocks + (balanced,)):
        C = O.union(Z, *groups)
        if i < len(blocks):
            assert C in todo
            todo.remove(C)
        else:
            assert C == merged
        assert set(groups) == {D for D in negative if D <= C}
        for a, b, w in remaining:
            if a in high or b in high:
                continue
            if (a in C) != (b in C):
                assert y[a] == y[b] == w == 0
            if a in C and b in C:
                for G in groups:
                    if a in G or b in G:
                        assert not w and a in G | O and b in G | O
                if a in Z and b in Z:
                    assert not w
    assert not todo
    stats["decompositions"] += 1


def examples():
    yield 1, []
    yield 3, [(0, 1, 1), (1, 2, 0), (1, 1, 1)]
    yield 4, [(0, 1, 1), (1, 0, 0), (2, 3, 0), (3, 3, 1)]
    # At six vertices the secondary objective matters. At eight, equality
    # in |U| <= 8K occurs with a blue PM and a partial optimum of three reds.
    for n in (6, 8, 10):
        yield n, [(i, i + 1, i % 2) for i in range(n - 1)]
    # Two distinct positive components contributing to the balanced triple.
    part = [(0, 5, 0), (0, 3, 1), (0, 4, 1), (1, 2, 1), (1, 3, 0), (2, 4, 0)]
    yield 12, part + [(x + 6, y + 6, c) for x, y, c in part] + [(1, 7, 0)]
    # Mixed second layer with the ordinary vertex deleted from a triangle.
    yield 8, part + [(6, 7, 0), (1, 6, 1), (1, 7, 1)]
    # Two ordinary blocks, each with its own three-vertex odd group.
    E = [(0, 11, 0), (0, 1, 1), (0, 3, 1), (1, 2, 1), (3, 4, 1), (1, 3, 0)]
    for i, t in ((1, 5), (3, 8)):
        E.extend([(i, t, 0), (i + 1, t + 1, 0)])
        E.extend((a, b, 0) for a, b in combinations(range(t, t + 3), 2))
    yield 12, E
    yield 4, [(0, 1, 0), (1, 2, 0), (1, 3, 0), (2, 3, 0)]


def main():
    if not __debug__:
        raise RuntimeError("The checks need assertions enabled")
    stats = Counter()
    for n, E in examples():
        verify(n, E, stats)
    # Absent, blue, red or both on every pair through four vertices.
    for n in range(5):
        pairs = tuple(combinations(range(n), 2))
        for table in product(range(4), repeat=len(pairs)):
            E = [(a, b, w) for (a, b), mask in zip(pairs, table) for w in (0, 1)
                 if mask & (1 << w)]
            verify(n, E, stats)
    rng = Random(100023)
    for n in (6, 8, 10, 12):
        for trial in range(100):
            E = [(a, b, int(not rng.randrange(3))) for a, b in combinations(range(n), 2)
                 if not rng.randrange(4)]
            if trial % 3:
                E.extend((a, a + 1, 0) for a in range(0, n, 2))
            if E:
                a, b, c = rng.choice(E)
                E.extend([(b, a, c), (a, b, c), (a, a, 1)])
            rng.shuffle(E)
            verify(n, E, stats)
    for key in ("positive sharp bound", "K > maximum PM red", "odd groups of size >= 3",
                "balanced nonempty", "merged balanced parts", "blocks with even remainder",
                "pure components of size >= 3", "mixed core and U"):
        assert stats[key], key
    print(stats)


if __name__ == "__main__":
    main()
