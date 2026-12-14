"""Independent vertex-subset enumeration for holes.py. No matching oracle."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

from holes import ConstantGraph, NotConstant


def brute(n, edges, mod=0):
    around = [[] for _ in range(n)]
    for i, (a, b, w) in enumerate(edges):
        around[a].append((b, w, i))
        around[b].append((a, w, i))

    @lru_cache(None)
    def visit(mask):
        if not mask:
            return {0: frozenset()}
        u = mask.bit_length()-1
        out = {}
        for v, w, i in around[u]:
            if mask & (1 << v):
                for z, match in visit(mask ^ (1 << u) ^ (1 << v)).items():
                    val = (w+z) % mod if mod else w+z
                    out[val] = match | {i}
        return out

    return lambda s: visit((1 << n)-1-sum(1 << v for v in s))


def check(n, edges, mod=0, limit=4, queries=None):
    oracle = brute(n, edges, mod)
    base = oracle([])
    try:
        h = ConstantGraph(n, edges, mod)
    except NotConstant:
        assert len(base) >= 2, (n, edges, mod, base)
        return Counter(rejected=1)
    except ValueError:
        assert not base, (n, edges, mod, base)
        return Counter(infeasible=1)
    assert set(base) == {h.baseline}, (n, edges, mod, base)
    if queries is None:
        queries = (t for k in range(0, min(n, limit)+1, 2)
                   for t in combinations(range(n), k))
    count = varied = cap = 0
    for s in queries:
        target = oracle(s)
        actual = h.delete(s)
        assert set(actual) == set(target), (n, edges, mod, s, actual, target)
        for z, ids in actual.items():
            assert sorted(x for i in ids for x in edges[i][:2]) == sorted(set(range(n))-set(s))
            cost = sum(edges[i][2] for i in ids)
            assert (cost % mod if mod else cost) == z
        count += 1
        cap = max(cap, len(s))
        varied += len(actual) > 1
    assert h.stats["peak"] <= cap
    return h.stats + Counter(accepted=1, queries=count, varied=varied)


def constant_labels(rng, n, pairs, prime):
    """Use the null space of all differences of matchings, enumerated
    directly as binary masks. Works on arbitrary simple or parallel inputs.
    """
    bitmask = brute(n, [(u, v, 1 << i) for i, (u, v) in enumerate(pairs)])([])
    if not bitmask:
        return [(u, v, 1) for u, v in pairs]
    basis = {}
    first = next(iter(bitmask.values()))
    for m in bitmask.values():
        a = [(int(i in m) - int(i in first)) % prime for i in range(len(pairs))]
        while any(a):
            i = next(i for i, x in enumerate(a) if x)
            if i not in basis:
                z = pow(a[i], -1, prime)
                basis[i] = [v*z % prime for v in a]
                break
            a = [(x-a[i]*y) % prime for x, y in zip(a, basis[i])]
    w = [rng.randrange(prime) for _ in pairs]
    for i, a in sorted(basis.items(), reverse=True):
        w[i] = (w[i]-sum(x*y for x, y in zip(a, w))) % prime
    return [(u, v, w[i]) for i, (u, v) in enumerate(pairs)]


def test_random(seed=3271, trials=60):
    rng = Random(seed)
    result = Counter()
    for n in (6, 8, 10, 12):
        for trial in range(trials):
            p = rng.choice((2, 3, 5, 101))
            pairs = [(i, i+1) for i in range(0, n, 2)]
            dens = rng.uniform(.04, .5)
            pairs += [(u, v) for u, v in combinations(range(n), 2) if rng.random() < dens]
            if trial % 2 == 0:
                # A small barrier, possibly with unusable and parallel portals.
                cut = rng.randrange(2, n//2 + 1)
                pairs = [(i, i+cut) for i in range(cut)]
                pairs += [(u, v) for u, v in combinations(range(2*cut, n), 2)
                          if rng.random() < .28 or (u % 2 == 0 and v == u+1)]
                pairs += [(u, v) for u in range(cut) for v in range(u+1, n) if rng.random() < .45]
                pairs += [(2*cut-1, v) for v in range(2*cut, n) if rng.random() < .64]
            perm = rng.sample(range(n), n)
            pairs = [(perm[u], perm[v]) for u, v in pairs]
            rng.shuffle(pairs)
            labels = constant_labels(rng, n, pairs, p)
            queries = [rng.sample(range(n), size) for size in (2, 4, 6) for _ in range(8)]
            result += check(n, labels, p, queries=queries)
            i = rng.randrange(len(labels))
            u, v, w = labels[i]
            labels[i] = u, v, w+1
            result += check(n, labels, p, limit=0)
    return result


def all_four():
    result = Counter()
    for choice in product((None, -2, 0, 1), repeat=6):
        edges = [(a, b, w) for (a, b), w in zip(combinations(range(4), 2), choice)
                 if w is not None]
        result += check(4, edges)
    return result


def all_six():
    """All red/blue simple graphs on six vertices, up to repetitions
    caused by coloring a fixed representative of every uncolored graph.
    """
    import networkx as nx
    total = Counter()
    for graph in nx.graph_atlas_g():
        if len(graph) != 6:
            continue
        for w in product((0, 1), repeat=graph.number_of_edges()):
            edges = [(*pair, z) for pair, z in zip(graph.edges, w)]
            total += check(6, edges, limit=6)
    return total


if __name__ == "__main__":
    print("four vertices", dict(sorted(all_four().items())), flush=True)
    print("random", dict(sorted(test_random().items())), flush=True)
    import sys
    if "--extended" in sys.argv:
        print("large random", dict(sorted(test_random(738971, 2000).items())), flush=True)
        print("six vertices", dict(sorted(all_six().items())), flush=True)
