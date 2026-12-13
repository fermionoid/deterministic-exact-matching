"""Finite checks accompanying klein.md. Only the matching check imports the solver."""
from collections import Counter
from functools import reduce
from itertools import combinations, permutations, product
from operator import xor


def three_marks():
    """Check all link sets. A finite-state walk search allows arbitrary repetitions."""
    nsets = 0
    count = 0
    options = [(), (0,), (1,), (0, 1)]
    pairs = list(permutations(range(3), 2))
    for labels in product(options, repeat=len(pairs)):
        arcs = dict(zip(pairs, labels))
        if any(x ^ y for i, j in combinations(range(3), 2)
               for x in arcs[i, j] for y in arcs[j, i]):
            continue
        nsets += 1
        steps = [(i, j, x) for (i, j), values in arcs.items() for x in values]
        # Edges of a new directed graph are pairs of composable links
        # which do not form the two consecutive sides of an odd triangle.
        adj = {}
        for i, j, x in steps:
            adj[i, j, x] = [(a, k, y) for a, k, y in steps
                             if a == j and (i == k or (1 ^ x ^ y) not in arcs[k, i])]
        for start in steps:
            q = [(start, 0)]
            reached = set(q)
            for e, b in q:
                count += 1
                for f in adj[e]:
                    nxt = f, b ^ e[2]
                    assert nxt != (start, 1), (arcs, start)
                    if nxt not in reached:
                        reached.add(nxt)
                        q.append(nxt)
    print(nsets, "valid link sets,", count, "reachable states, no odd closed exception")


def switches():
    """Check all offsets for two blocks meeting in four corresponding arms."""
    w = (0, 3, 2, 1)
    par = (0, 1, 1, 0)
    stats = Counter()
    for d in product(range(4), repeat=4):
        cross = {(q, r): w[q] ^ w[r] ^ d[q] ^ d[r] for q in (0, 1) for r in (2, 3)}
        if 3 in cross.values():
            stats["opposite"] += 1
        elif (d[0] ^ d[1]) == 3 or (d[2] ^ d[3]) == 3:
            stats["parallel"] += 1
        else:
            signs = [par[x] for x in d]
            if len(set(signs)) == 1:
                stats["uniform"] += 1
            else:
                assert signs[0] != signs[1] and signs[2] != signs[3]
                stats["split"] += 1
    print("256 prefix offsets, cases:", dict(stats))


def matching_check():
    import klein

    pairs = list(permutations(range(3), 2))
    sizes = Counter()
    boundaries = 0
    for choice in product((None, 0, 1, 2, 3), repeat=6):
        ref = [(i, i, 0) for i in range(3)]
        g = {(i, i): 0 for i in range(3)}
        g.update(zip(pairs, choice))
        sums = set()
        for perm in permutations(range(3)):
            vals = [g[p] for p in enumerate(perm)]
            if None not in vals:
                sums.add(reduce(xor, vals, 0))
        edges = [(i, j, w) for (i, j), w in g.items() if w is not None]
        adj = klein._arcs(3, edges, ref)
        assert klein.residues(3, edges) == sums
        assert klein._target(adj) == (3 in sums)
        sizes[len(sums)] += 1
        for mask in (1, 2):
            for k in range(4):
                for subset in combinations(range(3), k):
                    removed = set(subset)
                    groups = klein._blocks(adj, removed, mask)
                    if groups is not None:
                        assert klein._table(adj, removed, mask, groups) == sums
                        boundaries += 1
    print(sum(sizes.values()), "three-row graphs,", boundaries, "valid boundaries")
    print("attainable set sizes:", dict(sorted(sizes.items())))


if __name__ == "__main__":
    three_marks()
    switches()
    matching_check()
