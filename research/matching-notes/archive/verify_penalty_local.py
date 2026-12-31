"""Check section 99.1 against a direct minimum-live-vertex recursion."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

if __package__:
    from .penalty_local import tables
else:
    from penalty_local import tables


def subsets(items):
    items = tuple(items)
    for n in range(len(items) + 1):
        yield from combinations(items, n)


def check(edges, block, P, Q, stats):
    edges = tuple(edges)
    O, groups, Z = block
    V = (O | Z | P | Q).union(*groups)
    adj = {u: [] for u in V}
    for u, v, c in edges:
        adj[u].append((v, c))
        adj[v].append((u, c))

    @lru_cache(None)
    def costs(live):
        if not live:
            return {0}
        u = min(live)
        return {c + x for v, c in adj[u] if v in live
                for x in costs(live - {u, v})}

    expected = {(c, frozenset(S)) for S in subsets(O)
                for c in costs(V.difference(S))}
    # Retain all callbacks, then call them out of generator order.
    result = list(tables(edges, block, P, Q))
    seen, actual = set(), set()
    for cost, slots, restore in reversed(result):
        assert (cost, slots) not in seen
        seen.add((cost, slots))
        assert all(slot and slot <= O for slot in slots)
        assert all(a.isdisjoint(b) for a, b in combinations(slots, 2))
        for chosen in product(*slots):
            S = frozenset(chosen)
            ids = restore(S)
            assert isinstance(ids, tuple) and all(0 <= e < len(edges) for e in ids)
            endpoints = [v for e in ids for v in edges[e][:2]]
            assert len(endpoints) == len(set(endpoints)) and set(endpoints) == V - S
            assert sum(edges[e][2] for e in ids) == cost
            actual.add((cost, S))
            stats["restored"] += 1
            if any(sum((u in G) != (v in G) for u, v, _ in
                       (edges[e] for e in ids)) >= 3 for G in groups):
                stats["multi-contact"] += 1
        if any(len(slot) > 1 for slot in slots):
            stats["compressed"] += 1
    assert expected == actual, (edges, block, P, Q, expected - actual, actual - expected)
    stats["blocks"] += 1
    stats["balanced" if len(groups) == len(O) else "ordinary"] += 1
    stats["distinct choices"] += len(actual)
    stats["boxes"] += len(result)
    if not result:
        stats["infeasible"] += 1
    if any(cost >= 2 for cost, S in actual):
        stats["multiple red"] += 1
    return actual


def small(stats):
    O = frozenset((3, 8))
    for g in (1, 2):
        groups = tuple(frozenset((v,)) for v in (11, 13)[:g])
        block = O, groups, frozenset()
        required = [(3, 11), (8, 11 if g == 1 else 13)]
        for p, q in product(range(3), range(2)):
            P, Q = frozenset((21, 25)[:p]), frozenset((27,)[:q])
            extra = [(3, 13), (8, 11)] if g == 2 else []
            extra += list(product(P, (11, 13)[:g])) + list(product(Q, O))
            for pick in subsets(extra):
                blue = [(u, v, 0) for u, v in required + list(pick)]
                for parallel in subsets(((3, 8, 0), (8, 3, 1))):
                    check(blue + list(parallel), block, P, Q, stats)


def random_block(rng, stats):
    n = rng.randint(1, 5)
    g = n - rng.randrange(2)
    labels = iter(rng.sample(range(-120, 120), 50))

    def fresh(k):
        return [next(labels) for _ in range(k)]

    O = fresh(n)
    groups = [fresh(rng.choice((1, 1, 3, 5))) for _ in range(g)]
    Z = fresh(2 * rng.randrange(3))
    P, Q = fresh(rng.randrange(4)), fresh(rng.randrange(4))
    edges = set()
    for i, group in enumerate(groups):
        if len(group) > 1:
            for a, b in zip(group, group[1:] + group[:1]):
                edges.add((a, b, 0))
        # Ordinary shores contain a path spine. Balanced shores contain a PM.
        edges.add((O[i], group[0], 0))
        if g < n:
            edges.add((O[i + 1], group[-1], 0))
        for u, v in product(O + P, group):
            if rng.randrange(4) == 0:
                edges.add((u, v, 0))
    for i in range(0, len(Z), 2):
        edges.add((Z[i], Z[i + 1], 0))
    for u, v in list(combinations(Z, 2)) + list(product(Q, Z + O)):
        if rng.randrange(3) == 0:
            edges.add((u, v, 0))
    for u, v in list(combinations(O, 2)) + list(product(O, Z)):
        for c in (0, 1):
            if rng.randrange(3) == 0:
                edges.add((u, v, c))
    edges = sorted(edges)
    if edges:
        edges.append(rng.choice(edges))
    rng.shuffle(edges)
    edges = [(v, u, c) if rng.randrange(2) else (u, v, c) for u, v, c in edges]
    block = frozenset(O), tuple(map(frozenset, groups)), frozenset(Z)
    check(edges, block, frozenset(P), frozenset(Q), stats)


def main():
    stats = Counter()
    # Empty balanced block, two red O-Z edges, and blue parallel alternatives.
    empty = frozenset()
    check([], (empty, (), empty), empty, empty, stats)
    block = frozenset((0, 1)), (frozenset((2,)),), frozenset((4, 5))
    choices = check([(0, 2, 0), (1, 2, 0), (2, 3, 0), (4, 5, 0),
                     (0, 4, 1), (1, 5, 1), (4, 0, 0), (0, 1, 0)],
                    block, frozenset((3,)), empty, stats)
    assert {(c, empty) for c in range(3)} <= choices
    # A triangle must take three contacts in the zero-exit solution.
    check([(1, 2, 0), (2, 3, 0), (3, 1, 0), (4, 1, 0), (5, 2, 0), (6, 3, 0)],
          (frozenset((4, 5)), (frozenset((1, 2, 3)),), empty),
          frozenset((6,)), empty, stats)
    small(stats)
    rng = Random(99011)
    for _ in range(600):
        random_block(rng, stats)
    assert all(stats[k] > 0 for k in
               ("infeasible", "multi-contact", "multiple red", "compressed"))
    print(stats)


if __name__ == "__main__":
    main()
