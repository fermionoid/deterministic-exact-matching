"""Independent finite checks of exposure_lift.md. Run with Python 3.9+.

Use only direct enumeration of ordinary matchings. In particular, neither
the exposure implementation nor a blossom / matroid library is used here.
Vertex sets are bit masks. A single bit denotes the vertex itself.
"""

from collections import Counter
from itertools import combinations, product
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def size(mask):
    return bin(mask).count("1")


def subsets(mask):
    original = mask
    while mask:
        yield mask
        mask = (mask - 1) & original
    yield 0


def graphs(edges):
    edges = list(edges)
    for k in range(len(edges) + 1):
        yield from combinations(edges, k)


def adjacency(n, edges):
    adj = {1 << i: 0 for i in range(n)}
    for u, v in edges:
        adj[1 << u] |= 1 << v
        adj[1 << v] |= 1 << u
    return adj


def matchings(adj, mask):
    if not mask:
        yield ()
        return
    u = mask & -mask
    for v in bits(adj[u] & mask):
        for rest in matchings(adj, mask ^ u ^ v):
            yield ((u, v),) + rest


def has_pm(adj, mask):
    if not mask:
        return True
    # Process high-numbered (often forced) columns before the dense rows.
    u = 1 << (mask.bit_length() - 1)
    for v in bits(adj[u] & mask):
        if has_pm(adj, mask ^ u ^ v):
            return True
    return False


def neighbors(adj, mask):
    out = 0
    for x in bits(mask):
        out |= adj[x]
    return out & ~mask


def one_block(adj, D, Y, W, stats):
    """The mandatory cross edges pair X in D to Y. W consists of R minus Y."""
    U = neighbors(adj, D)
    choices = []
    for y in bits(Y):
        # Explicitly try all partners of the new dummy vertex.
        live = W | y
        choices.append(sum(z for z in bits(U & live) if has_pm(adj, live ^ z)))
    stats["graphs"] += 1
    if all(choices):
        assert has_pm(adj, D | Y | W), (adj, D, Y, W)
        stats["all relaxations feasible"] += 1
        if not has_pm(adj, W):
            stats["nontrivial lifts"] += 1
            if not set.intersection(*(set(bits(Z)) for Z in choices)):
                stats["no common outside partner"] += 1
    elif any(choices) and not has_pm(adj, D | Y | W):
        stats["one relaxation gives false positive"] += 1


def single_checks(stats):
    # K3, all edges in R on five vertices, every subset of D x W.
    # Additional edges D -> Y cannot affect the contracted tests: each y
    # already has a mandatory neighbor. They can only help the original PM.
    triangle = tuple(combinations(range(3), 2))
    for extra in graphs(list(combinations(range(3, 6), 2)) + list(product(range(3), (4, 5)))):
        one_block(adjacency(6, triangle + ((0, 3),) + extra), 7, 8, 48, stats)
    forced = ((0, 3), (1, 4), (2, 5))
    optional = list(combinations(range(3, 8), 2)) + list(product(range(3), (6, 7)))
    for extra in graphs(optional):
        one_block(adjacency(8, triangle + forced + extra), 7, 56, 192, stats)

    # Enumerate all labelled factor-critical D on five vertices with the
    # required residual PM. Keep at most one neighbor per outside column in
    # D, sufficient by monotonicity. Skip W with a PM (trivial direct lift).
    # With W unmatched the retained y must have at least one edge into W.
    for edges in graphs(combinations(range(5), 2)):
        D = 31
        adj = adjacency(5, edges)
        if not all(has_pm(adj, D ^ x) for x in bits(D)):
            continue
        for t in (3, 5):
            if not has_pm(adj, D ^ ((1 << t) - 1)):
                continue
            stats["factor-critical D, t=" + str(t)] += 1
            Y = ((1 << t) - 1) << 5
            W = 3 << (5 + t)
            forced = tuple((i, i + 5) for i in range(t))
            # For t=5 sparsify each y to one chosen witness edge into W.
            # A surviving relaxation uses only its own y from the group.
            for pattern in product((1, 2, 3) if t == 3 else (1, 2), repeat=t):
                outer = tuple((5 + i, 5 + t + j) for i, p in enumerate(pattern)
                              for j in range(2) if (p >> j) & 1)
                for links in product(range(-1, 5), repeat=2):
                    extra = tuple((u, 5 + t + j) for j, u in enumerate(links) if u >= 0)
                    one_block(adjacency(7 + t, edges + forced + outer + extra), D, Y, W, stats)

    # Larger C_0 = R - Y, including deficiency-two graphs with more than
    # two exposable vertices. Extra edges can leave through D - X only.
    cycle = tuple((i, (i + 1) % 7) for i in range(7))
    forced = tuple((i, i + 7) for i in range(3))
    for w in (4, 6):
        outside = range(10, 10 + w)
        links = tuple((3 + i % 4, v) for i, v in enumerate(outside))
        targets = list(product(outside, repeat=3)) if w == 4 else [(10, 11, 12)]
        for R in graphs(combinations(outside, 2)):
            for pattern in targets:
                outer = tuple(zip((7, 8, 9), pattern))
                adj = adjacency(10 + w, cycle + forced + links + outer + R)
                one_block(adj, 127, 7 << 7, ((1 << w) - 1) << 10, stats)


def two_blocks(adj, W, stats):
    """Two disjoint triangles with prescribed triples, no edges between D's."""
    D, E, Y, Z = 7, 56, 7 << 6, 7 << 9
    U, V = neighbors(adj, D), neighbors(adj, E)
    choices = {}
    for y, z in product(bits(Y), bits(Z)):
        live = W | y | z
        choices[y, z] = {(a, b) for a in bits(live & U) for b in bits(live & V & ~a)
                         if has_pm(adj, live ^ a ^ b)}
    # Test both intermediate contractions, even if only one row or column
    # passes. Neither dummy is forced to take its own prescribed endpoint.
    for y in bits(Y):
        if all(choices[y, z] for z in bits(Z)):
            mask = W | y | Z | E
            assert any(has_pm(adj, mask ^ a) for a in bits(U & mask)), (adj, y)
            stats["rows lifted"] += 1
    for z in bits(Z):
        if all(choices[y, z] for y in bits(Y)):
            mask = W | z | Y | D
            assert any(has_pm(adj, mask ^ b) for b in bits(V & mask)), (adj, z)
            stats["columns lifted"] += 1
    stats["graphs"] += 1
    if all(choices.values()):
        assert has_pm(adj, D | E | Y | Z | W), adj
        stats["all nine feasible"] += 1
        if not has_pm(adj, W):
            stats["nontrivial joint lifts"] += 1
            if all(not set.intersection(*({ab[j] for ab in options}
                                          for options in choices.values())) for j in (0, 1)):
                stats["both dummies have to switch"] += 1
    elif any(choices.values()) and not has_pm(adj, D | E | Y | Z | W):
        stats["one joint choice gives false positive"] += 1


def double_checks(stats, rng):
    base = [(i + k, j + k) for k in (0, 3) for i, j in combinations(range(3), 2)]
    base += [(i, i + 6) for i in range(6)]
    # Four isolated outside vertices. All functions assigning each y a
    # neighbor, and each outside vertex one of the two incident D blocks.
    # Include shifts in which vertex of each triangle takes the new edge.
    for side in product((0, 3), repeat=4):
        links = [(s + j % 3, 12 + j) for j, s in enumerate(side)]
        for targets in product(range(12, 16), repeat=6):
            outer = list(zip(range(6, 12), targets))
            two_blocks(adjacency(16, base + links + outer), 15 << 12, stats)
    # More general edges within R and across blocks to other groups' Y.
    for _ in range(1500):
        n = rng.choice((14, 16, 18))
        optional = list(combinations(range(6, n), 2)) + list(product(range(6), range(6, n)))
        extra = [e for e in optional if not rng.randrange(5)]
        two_blocks(adjacency(n, base + extra), ((1 << n) - 1) ^ 4095, stats)


def decompose(adj, C):
    """Gallai-Edmonds via every possible exposed set of H[C]."""
    covered = [I for I in subsets(C) if not size(I) % 2 and has_pm(adj, I)]
    maximum = max(map(size, covered))
    D = 0
    for I in covered:
        if size(I) == maximum:
            D |= C ^ I
    A = neighbors(adj, D) & C
    P = C ^ D ^ A
    assert has_pm(adj, P)
    blocks = []
    while D:
        block = D & -D
        while neighbors(adj, block) & D:
            block |= neighbors(adj, block) & D
        assert all(has_pm(adj, block ^ x) for x in bits(block))
        blocks.append(block)
        D ^= block
    return blocks, A, P


def saturations(rows, used=0):
    if not rows:
        yield ()
        return
    for u in bits(rows[0] & ~used):
        for rest in saturations(rows[1:], used | u):
            yield (u,) + rest


def paths(W, S, d, f, choices, stats):
    """Follow precisely the edges in f_y and f, ignoring alternating cycles."""
    sources = W ^ sum(f)
    common = {}
    terminals = 0
    seen = set()
    for chosen in choices:
        step = {u: v for u, v in zip(chosen, f) if u != v}
        for u, v in step.items():
            assert common.setdefault(u, v) == v and not u & S
        visited = ends = 0
        for b in bits(sources):
            path = [b]
            while True:
                u = path[-1]
                assert not visited & u
                visited |= u
                if u not in step:
                    ends |= u
                    break
                path.append(step[u])
            seen.add(tuple(path))
        assert ends == W ^ sum(chosen)
        terminals |= ends
    assert 2 * size(terminals) <= 3 * d
    assert 2 * len(seen) <= 3 * d * d
    assert sum(bool(p[-1] & S) for p in seen) <= d
    stats["path systems"] += 1


def certificates(adj, N, stats):
    """Every S, every PM of H-S, every same-size S', and all certificate Y."""
    V = sum(adj)
    blocks, A, P = decompose(adj, V ^ N)
    W = A | N
    d = size(W) - len(blocks)
    fs = list(saturations([neighbors(adj, D) & W for D in blocks]))
    bases = {W ^ sum(f) for f in fs}
    witnesses = {}
    by_size = {}
    for S in subsets(N):
        by_size.setdefault(size(S), []).append(S)
        if size(V ^ S) % 2:
            continue
        for M in matchings(adj, V ^ S):
            mates = dict(M)
            mates.update((y, x) for x, y in M)
            groups = tuple(sum(mates[x] for x in bits(D) if mates[x] & W) for D in blocks)
            # Equal (S, groups) give identical certificate tests.
            witnesses.setdefault(S, set()).add(groups)
            stats["witness PMs"] += 1
    assert {B for B in bases if not B & A} == {S for S in witnesses if size(S) == d}
    assert not witnesses or max(map(size, witnesses)) == d
    stats["shores"] += 1
    for S, families in witnesses.items():
        for groups in families:
            assert all(size(G) % 2 for G in groups)
            F = W ^ S ^ sum(groups)
            assert has_pm(adj, F | P)
            assert d == size(S) + size(F) + sum(size(G) - 1 for G in groups)
            choices = list(product(*(tuple(bits(G)) for G in groups)))
            active = sum(size(G) > 1 for G in groups)
            ys = {W ^ S ^ sum(chosen) for chosen in choices}
            assert len(ys) == len(choices) <= 3 ** ((d - size(S)) // 2)
            assert all(S | Y in bases for Y in ys)
            stats["certificates"] += 1
            stats["certificates using A"] += int(any(A & Y for Y in ys))
            # Exhaust all references on the small shores, two on large ones.
            for f in fs if len(fs) <= 12 else (fs[0], fs[-1]):
                paths(W, S, d, f, choices, stats)
            for T in by_size[size(S)]:
                stats["replacements tested"] += 1
                hits = sum(T | Y in bases for Y in ys)
                if hits == len(ys):
                    assert T in witnesses, (adj, N, S, groups, T)
                    if T != S:
                        stats["proper replacements"] += 1
                        stats["proper replacements with active block"] += int(active >= 1)
                        stats["proper replacements with two active blocks"] += int(active >= 2)
                elif T not in witnesses and hits:
                    stats["partial certificate false positives"] += 1


def indispensable(k, bad, allow):
    """k active triangles. Exactly one of 3^k choices fails unless allow.

    Columns y_ij, a_i, u_i. Before replacement expose all u_i and use
    x_ij--y_ij, p_i--a_i. Afterward expose all a_i. The forced u_i--x_i,bad
    leave k special y's with just k-1 possible mates. In the contracted
    test this deficit is visible only when all special y's are retained.
    """
    X = range(3 * k)
    rows = range(3 * k, 4 * k)
    y = [4 * k + x for x in X]
    a = range(7 * k, 8 * k)
    u = range(8 * k, 9 * k)
    special = {y[3 * i + j] for i, j in enumerate(bad)}
    edges = list(zip(X, y)) + list(zip(rows, a))
    edges += [(u[i], 3 * i + j) for i, j in enumerate(bad)]
    edges += [(p, v) for p, v in product(rows, y)
              if allow or p != rows[-1] or v not in special]
    for i in range(k):
        edges += list(combinations(range(3 * i, 3 * i + 3), 2))
    adj = adjacency(9 * k, edges)
    V = sum(adj)
    N = sum(1 << v for v in y + list(a) + list(u))
    S = sum(1 << v for v in u)
    T = sum(1 << v for v in a)
    assert has_pm(adj, V ^ S) and has_pm(adj, V ^ T) == allow
    # Test each retained set after taking the forced dummy edges to u_i.
    failures = []
    for chosen in product(range(3), repeat=k):
        live = sum(1 << v for v in rows)
        live |= sum(1 << y[3 * i + j] for i, j in enumerate(chosen))
        # u_i's force the triangle rows. Only the singleton rows remain.
        if not has_pm(adj, live):
            failures.append(chosen)
    assert failures == ([] if allow else [bad])
    return adj, N


def certificate_checks(stats, rng):
    # All labelled graphs through five vertices and all port sets. On six
    # vertices all graphs with three fixed ports (others by relabelling).
    for n in range(7):
        V = (1 << n) - 1
        for edges in graphs(combinations(range(n), 2)):
            adj = adjacency(n, edges)
            for N in subsets(V) if n <= 5 else (56,):
                certificates(adj, N, stats)
    # A genuine GE neighbor A can be a frozen column in an active group:
    # triangle 012 and singleton rows 3,4 all adjacent to A={5}.
    fixed = [(0, 1), (1, 2), (2, 0), (0, 5), (3, 5), (4, 5),
             (1, 6), (2, 7), (3, 8), (4, 9)]
    for extra in graphs(product(range(5), (10, 11))):
        certificates(adjacency(12, fixed + list(extra)), 63 << 6, stats)
    for _ in range(500):
        n = rng.randrange(7, 13)
        edges = [e for e in combinations(range(n), 2) if not rng.randrange(3)]
        N = sum(1 << i for i in range(n) if rng.randrange(2))
        certificates(adjacency(n, edges), N, stats)
    for k in range(1, 5):
        for bad in product(range(3), repeat=k):
            for allow in (False, True):
                adj, N = indispensable(k, bad, allow)
                if k <= 2 and not any(bad):
                    certificates(adj, N, stats)
                stats["indispensability examples and controls"] += 1


def main():
    if not __debug__:
        raise RuntimeError("The checks need assertions enabled")
    rng = Random(5)
    single, double, cert = Counter(), Counter(), Counter()
    single_checks(single)
    assert single["no common outside partner"] and single["one relaxation gives false positive"]
    print("Single", single, flush=True)
    double_checks(double, rng)
    assert double["both dummies have to switch"]
    print("Double", double, flush=True)
    certificate_checks(cert, rng)
    assert cert["certificates using A"] and cert["proper replacements with two active blocks"]
    assert cert["partial certificate false positives"]
    print("Certificates", cert)


if __name__ == "__main__":
    main()
