"""Check §99.3 menus by exhaustive matchings on uncontracted blocks."""
from functools import lru_cache
from itertools import combinations, product
from random import Random

if __package__:
    from .penalty_mark import menus
else:
    from penalty_mark import menus


def _subsets(pool):
    for k in range(len(pool) + 1):
        yield from map(frozenset, combinations(sorted(pool), k))


def _reference(edges, block):
    O, groups, Z = block
    owner = {v: i for i, group in enumerate(groups) for v in group}
    adj = {}
    for u, v, cost in edges:
        cross = (owner.get(u), owner.get(v))
        label = None if cross[0] == cross[1] else owner.get(u, owner.get(v))
        for x, y in ((u, v), (v, u)):
            adj.setdefault(x, []).append((y, cost, label))

    @lru_cache(None)
    def go(vertices, used, cost):
        if not vertices:
            return len(used) == len(groups) and cost in (None, 0)
        u = min(vertices, key=lambda v: len(adj.get(v, ())))
        for v, c, label in adj.get(u, ()):
            if v not in vertices or label in used:
                continue
            if cost is None and u not in owner and v not in owner:
                continue
            if cost is not None and cost < c:
                continue
            after = used if label is None else used | {label}
            if go(vertices - {u, v}, after, None if cost is None else cost - c):
                return True
        return False

    def possible(rows, holes, cost=None):
        V = O.difference(holes).union(rows, owner)
        if cost is not None:
            V = V | Z
        return go(V, frozenset(), cost)
    return possible


def _verify(edges, block, P, Q, cost, force):
    O, groups, Z = block
    r, a = len(P) + len(Q), 2 - len(Q)
    possible = _reference(edges, block)
    expected = {frozenset(S) for S in combinations(O, r - 1)
                if possible(P | Q, S, cost)}
    got, tested = set(), 0
    for (tree, D), bad, slots, recover in menus(edges, block, P, Q, cost, force=force):
        assert len(slots) == r - 1 and all(slots)
        assert sum(map(len, slots)) + len(bad) == len(bad.union(*slots))
        assert bad == {v for v in O if not any(possible(J, {v}, cost) for J in D)}
        assert all(Q <= J <= P | Q and len(J) == 2 for J in D)
        positions = frozenset(range(a, len(P) + 1))
        forests = {}
        for rows in _subsets(P):
            verts = set(range(len(P) + 1))
            parts = []
            while verts:
                part = {verts.pop()}
                while True:
                    extra = {x for u, pair in zip(sorted(P), tree)
                             if u not in rows and not part.isdisjoint(pair)
                             for x in pair} - part
                    if not extra:
                        break
                    part.update(extra)
                    verts -= extra
                parts.append(part)
            assert len(parts) == len(rows) + 1
            forests[rows] = parts
        assert D == {(P - rows) | Q for rows, parts in forests.items()
                     if all(len(part & positions) == 1 for part in parts)}

        for choice in product(*slots):
            tested += 1
            S = frozenset(choice)
            ids = recover(S)
            covered = [v for e in ids for v in edges[e][:2]]
            A = frozenset(covered) & O
            assert len(A) == a and A.isdisjoint(S)
            assert len(covered) == len(set(covered)) and set(covered) == A | Q | Z
            assert sum(edges[e][2] for e in ids) == cost
            assert all(possible(P - J, S) for J in D)

            def compatible(labels, marked):
                for J, parts in forests.items():
                    for I in _subsets(positions):
                        if not all(len(piece & (labels | I)) == 1 for piece in parts):
                            continue
                        holes = marked.union(choice[i - a] for i in I)
                        if not possible(J, holes):
                            return False
                return True

            assert compatible(set(range(a)), A)
            assert all(any(compatible({i}, {o}) for i in range(a)) for o in bad)
            got.add(S)
    assert expected == got, (cost, force, expected, got)
    return len(expected), tested


def _case(rng, p, q, extra):
    n = p + 1 + extra
    O = frozenset(3 * i for i in range(n))
    groups = tuple(frozenset(range(100 + 3*i, 100 + 3*i + (3 if i == 0 else 1)))
                   for i in range(n - 1))
    Z = frozenset(range(60, 64))
    P = frozenset(range(30, 30 + p))
    Q = frozenset([50]) if q else frozenset()
    # Each group touches adjacent ordinary vertices, hence every ordinary
    # singleton is exposable. Add nontrivial groups and parallel edges.
    edges = [(60, 61, 0), (62, 63, 0), (61, 62, 0), (0, 60, 1), (0, 60, 0)]
    for i, group in enumerate(groups):
        edges.extend((u, v, 0) for u, v in combinations(group, 2))
        required = {3*i, 3*i + 3}
        if i < p:
            required.add(30 + i)
        for v in O | P:
            if v in required or rng.random() < .19:
                edges.append((v, rng.choice(sorted(group)), 0))
    edges.extend([(0, 3, 0), (0, 3, 1), (3, 63, 1)])
    if q:
        edges.extend([(50, 63, 0), (50, 3, 0)])
    for u in O | Q:
        for v in Z:
            if rng.random() < .12:
                edges.append((u, v, 0 if u in Q else rng.randrange(2)))
    rng.shuffle(edges)
    return tuple(edges), (O, groups, Z), P, Q


if __name__ == "__main__":
    rng = Random(920881)
    results = []
    for q in range(2):
        for i in range(12):
            args = _case(rng, 3 - q + i % 3, q, i % 2)
            for cost in range(3):
                results.append(_verify(*args, cost, False))
                if i == 0 or q and i % 3 == 0:
                    results.append(_verify(*args, cost, True))
    print(f"{len(results)} runs, {sum(a for a, b in results)} feasible exit sets, "
          f"{sum(b for a, b in results)} lifted transversals")
