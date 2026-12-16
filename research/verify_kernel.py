"""Internal checks for degree-gap.md. Run with assertions enabled.

The bit mask oracle works directly on the input graph. The population checks
enumerate all ordinary pair counts after independent external uses. No result
here establishes an asymptotic statement.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

import networkx as nx

import degree_kernel as dk
from verify_general import sample


def oracle(n, E):
    adj = [[] for _ in range(n)]
    for i, (x, y, w) in enumerate(E):
        u, v = sorted([x, y])
        adj[u].append((1 << v, w, i))

    def options(m):
        bit = m & -m
        for b, w, i in adj[bit.bit_length()-1]:
            if m & b:
                yield m ^ bit ^ b, w, i

    @lru_cache(None)
    def go(m):
        if not m:
            return 1
        r = 0
        for child, w, i in options(m):
            r |= go(child) << w
        return r

    spectrum = {}
    all_mask = (1 << n)-1
    bits = go(all_mask)
    for t in range(n//2+1):
        if bits >> t & 1:
            M = []
            m, k = all_mask, t
            while m:
                child, w, i = next(z for z in options(m)
                                   if k >= z[1] and go(z[0]) >> (k-z[1]) & 1)
                M.append(i)
                m, k = child, k-w
            spectrum[t] = tuple(M)
    go.cache_clear()
    return spectrum


def validate(n, E, M):
    assert all(type(i) is int and 0 <= i < len(E) for i in M)
    assert sorted(x for i in M for x in E[i][:2]) == list(range(n))
    return sum(E[i][2] for i in M)


def audit(K, all_targets=True):
    G = K.G
    n, E = G.n, G.E
    exact = oracle(n, E)
    table = K.table()
    assert table.keys() == exact.keys(), (n, E, K.info, sorted(exact), sorted(table))
    stats = Counter(costs=len(exact), no_matching=int(not exact))
    for t, M in table.items():
        assert validate(n, E, M) == t
    if K.solved is None:
        assert K.n <= n
        stats["shrunk"] += K.n < n
        stats["nonconstant"] += K.L > 0
        stats["nonzero_offset"] += K.alpha > 0
        stats["special"] += K.info["special_classes"] > 0
        if len({tuple(sorted(e[:2])) for e in E}) == len(E):
            assert len({tuple(sorted(e[:2])) for e in K.edges}) == len(K.edges)
        reduced = oracle(K.n, K.edges)
        full = set()
        for a, M in reduced.items():
            for x in range(0, 2*K.L+1, 2):
                actual = validate(n, E, K.lift(M, x))
                assert actual == a+K.alpha+x
                full.add(actual)
                stats["lifted"] += 1
        assert full == set(exact)
        if nx.is_bipartite(G.H) and K.info["bipartite_form"]:
            assert nx.is_bipartite(nx.Graph([e[:2] for e in K.edges]))
    if all_targets:
        for t in range(-1, n//2+2):
            J = K.instance(t)
            result = oracle(J["n"], J["edges"])
            assert (t in exact) == (J["r"] in result), (E, t, J)
            if t in exact:
                assert validate(n, E, K.recover(t, result[J["r"]])) == t
            stats["decisions"] += 1
    stats["swaps"] += K.info.get("swaps", 0)
    return stats


def ranked(G, U, W, rng, chance):
    for x in U:
        for y in W:
            if x < y and rng.randrange(100) < chance:
                G.append((x, y, rng.randrange(2)))


def shaped(i):
    """Xor blocks with arbitrary exceptional assignments and special edges."""
    rng = Random(894004+i)
    mode = i % 4
    bip = mode >= 2
    size = rng.choice([8, 10, 12, 14, 16])
    p = rng.randrange(0, min(5, size-4))
    k = 1+mode%2
    E = []
    h = [rng.randrange(2) for _ in range(size)]
    bodies = [[] for _ in range(k)]
    for v in range(p, size):
        bodies[rng.randrange(k)].append(v)
    blocks = []
    for U in bodies:
        if bip:
            a = max(0, len(U)//2-rng.randrange(0, 3))
            A, B = U[:a], U[a:]
            blocks.append((A, B))
            pairs = product(A, B)
        else:
            blocks.append((U,))
            pairs = combinations(U, 2)
        theta = rng.randrange(2)
        density = rng.choice([80, 96, 100, 100, 100])
        for x, y in pairs:
            if rng.randrange(100) < density:
                E.append((x, y, h[x] ^ h[y] ^ theta))
    if mode == 2:
        B = blocks[0][1]
        ranked(E, B, B, rng, 65)
    if mode == 3:
        for x, y in product(blocks[0][1], blocks[1][1]):
            if rng.randrange(2):
                E.append((x, y, rng.randrange(2)))
    ranked(E, range(p), range(size), rng, 62)
    for x, y, w in list(E):
        if min(x, y) < p and rng.randrange(8) == 0:
            E.append((y, x, rng.randrange(2)))
    rng.shuffle(E)
    G = dk.Input(size, E)
    if not oracle(size, E):
        return Counter(skipped=1)
    K = dk.structured(dk.Shape(G, blocks, bip))
    return audit(K)


def direct_counts(bip, available, theta):
    if bip:
        a, b, c, d = available
        if a+b != c+d:
            return set()
        return {a+c-2*q for q in range(min(a, c)+1) if a-q <= d and c-q <= b}
    a, b = available
    return {(a+b)//2-z if theta else z for z in range(min(a, b)+1)
            if (a-z) % 2 == (b-z) % 2 == 0}


def populations(i):
    """Check the interval identity for every external-use vector of this case."""
    rng = Random(768945+i)
    bip = i % 3 == 0
    theta = 0 if bip else i % 3-1
    cells = list(product(range(1+int(bip)), range(2)))
    guards = {d: rng.randrange(0, 5) for d in cells}
    sizes = {d: guards[d]+rng.randrange(0, 46) for d in cells}
    if bip and i % 2 == 0:
        a, b, c, d = cells
        gap = sizes[a]+sizes[b]-sizes[c]-sizes[d]
        if gap > 0:
            sizes[d] += gap
        else:
            sizes[a] -= gap
    small, alpha, L = dk.trim(bip, sizes, guards, theta)
    assert all(guards[d] <= small[d] <= sizes[d] for d in cells)
    cnt = Counter()
    for use in product(*(range(guards[d]+1) for d in cells)):
        def spectrum(D):
            return direct_counts(bip, [D[d]-k for k, d in zip(use, cells)], theta)
        whole = spectrum(sizes)
        short = spectrum(small)
        rhs = {x+alpha+2*j for x in short for j in range(L+1)}
        assert whole == rhs, (sizes, guards, use, theta, small, alpha, L)
        cnt["external"] += 1
        cnt["feasible"] += bool(whole)
        cnt["totals"] += len(whole)
    return cnt


def partner(i):
    """Adversarial overlap in the colored-neighbor lists."""
    rng = Random(56321+i)
    p, n = rng.randint(1, 4), rng.randint(2, 10)
    E = [(x, p+y, w) for x, y, w in product(range(p), range(n), (0, 1))
         if rng.randrange(6) < 2]
    G = dk.Input(p+n, E)
    D = set(range(p, p+n))
    S = dk.Shape(G, [(D,)], False)
    retained = dk.protect(S, {0: D}, [])
    A = {(x, b): {v for u, v, w in E if u == x and b == w}
         for x, b in product(range(p), (0, 1))}
    R = {E[j][1] for j in retained}

    def lists(scope):
        masks = {0}
        for v in scope:
            options = [1 << j for j, a in enumerate(A) if v in A[a]]
            masks |= {m | b for m in masks for b in options}
        return masks

    all_subsets = lists(D)
    assert all_subsets == lists(R)
    assert len(R) == max(m.bit_count() for m in all_subsets)
    return Counter(subsets=2**(2*p), feasible=len(all_subsets), deleted=len(D-R))


def pinned(i):
    n, E = sample("mix_8", i)
    G = dk.Input(n, E)
    out = {}
    ends = G.optima()
    for M, sign in zip(ends, (1, -1)):
        out[validate(n, E, M)] = M
        dk.near_end(G, out, M, sign, 4)
    expected = oracle(n, E)
    assert out.keys() == expected.keys()
    return Counter(costs=len(expected))


def regions(i):
    """Two dense blocks with a large special class, or nearly complete colors."""
    rng = Random(42+i)
    kind = i % 4
    if kind == 0:
        # Two 3 by 4 boards. Exactly one special edge has to be used.
        blocks = [(range(3), range(3, 7)), (range(7, 10), range(10, 14))]
        E = [(x, y, int(x % 2 == 0)) for A, B in blocks for x, y in product(A, B)]
        E.extend((x, y, (x+y+i//4) % 2) for x, y in product(blocks[0][1], blocks[1][1]))
        n, bip = 14, True
    elif kind == 1:
        # A second shore with an arbitrary simple graph on ten vertices.
        n, bip = 18, True
        A, B = range(8), range(8, 18)
        blocks = [(A, B)]
        E = [(x, y, x % 2) for x, y in product(A, B)]
        E += [(x, y, rng.randrange(2)) for x, y in combinations(B, 2)]
    elif kind == 2:
        # Within one type the naive pairing hits every missing pair.
        n, bip = 12, False
        blocks = [(range(n),)]
        E = [(x, y, (i//4) & 1) for x, y in combinations(range(n), 2)
             if x//2 != y//2]
    else:
        # Each retained row and column misses one edge, all labels compatible.
        n, bip = 20, True
        blocks = [(range(10), range(10, 20))]
        E = [(x, 10+y, ((x//5) ^ (y//5) ^ (i//4)) & 1)
             for x, y in product(range(10), repeat=2) if x != y]
    rng.shuffle(E)
    G = dk.Input(n, E)
    K = dk.structured(dk.Shape(G, blocks, bip))
    result = audit(K)
    if kind in (0, 1):
        assert result["special"] or K.info["exceptional"]
    if kind == 2:
        assert result["swaps"] > 0
    return result


def intervals(i):
    """Full-size branch, with a known spectrum supplied by disjoint switches."""
    mode = i % 3
    size = 88
    if mode == 0:
        n, red = size, {(4*j, 4*j+2) for j in range(9+i % 6)}
        E = [(x, y, int((x, y) in red)) for x, y in combinations(range(n), 2)]
    elif mode == 1:
        n, red = 2*size, {(2*j, size+2*j) for j in range(9+i % 6)}
        E = [(x, y, int((x, y) in red)) for x, y in product(range(size), range(size, n))]
    else:
        n, red = size, {(2*j, 2*j+1) for j in range(9+i % 6)}
        E = [(x, y, 0) for x, y in combinations(range(n), 2)]
        E.extend((x, y, 1) for x, y in sorted(red))
    if (i//3) % 2:
        E = [(x, y, 1-w) for x, y, w in E]
        wanted = set(range(n//2-len(red), n//2+1))
    else:
        wanted = set(range(len(red)+1))
    K = dk.reduce(n, E)
    assert K.info["branch"] == "unit intervals", K.info
    assert K.solved.keys() == wanted
    for t, M in K.solved.items():
        assert validate(n, E, M) == t
    return Counter(costs=len(wanted), units=K.info["units"])


def examples():
    assert dk.reduce(0, []).table() == {0: ()}
    assert dk.reduce(1, []).table() == {}
    for i in (0, 1, 2, 3):
        regions(i)
    # A fully mixed clique of order 12 reduces to an empty graph plus a range.
    E = [(u, v, (u ^ v) & 1) for u, v in combinations(range(12), 2)]
    K = dk.reduce(12, E)
    assert (K.n, K.alpha, K.L) == (0, 0, 3)
    assert sorted(K.table()) == [0, 2, 4, 6]
    # A graph with protected assignments and nontrivial residual choices.
    E = [(u, v, (u ^ v) & 1) for u, v in combinations(range(2, 16), 2)]
    E += [(0, 2, 0), (0, 4, 0), (0, 3, 1), (1, 2, 0), (1, 4, 1), (0, 1, 0)]
    S = dk.Shape(dk.Input(16, E), [(range(2, 16),)], False)
    K = dk.structured(S)
    assert 0 < K.n < 16 and K.L and K.info["protected"]
    stats = audit(K)
    return dict(n=K.n, L=K.L, alpha=K.alpha, costs=sorted(K.table()), audit=stats)


def run(family, start, stop):
    counts = Counter()
    custom = {"shaped": shaped, "partner": partner, "intervals": intervals,
              "populations": populations, "pinned": pinned, "regions": regions}
    for i in range(start, stop):
        if family in custom:
            counts.update(custom[family](i))
        else:
            n, E = sample(family, i)
            counts.update(audit(dk.reduce(n, E)))
        counts["cases"] += 1
    return dict(counts), {}


FAMILIES = {"four": 4096, "six": 32768, "mix_8": 900, "mix_10": 600, "mix_12": 200,
            "shaped": 4000, "partner": 5000, "populations": 30000, "pinned": 200,
            "regions": 240, "intervals": 12}

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print("examples", examples())
    for name, limit in FAMILIES.items():
        print(name, run(name, 0, limit if args.full else 3)[0])
