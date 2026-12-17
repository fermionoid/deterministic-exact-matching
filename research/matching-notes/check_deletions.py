"""Physical matching enumeration for the deletion and reopening subroutines.

Run with assertions enabled. All inputs are built locally.
"""


def proxy_ports():
    """Enumerate odd blocks and compare forced, free and reassigned proxy ports."""
    from functools import lru_cache
    from itertools import combinations, product
    from collections import Counter

    stats = Counter()
    different = Counter()

    def check(block_sizes, links, ds, special=False):
        B = set(range(len(block_sizes)))
        U, n = [], len(B)
        for h in block_sizes:
            U.append(set(range(n, n + h)))
            n += h
        V = set(range(n))
        idx = {v: i for i, vs in enumerate(U) for v in vs}
        E, w = [], []

        def add(a, b, c):
            E.append((a, b))
            w.append(c)

        def big(j):
            return (-1) ** j * ((1 << (75 + 13 * j)) + j * j + 3 * j + 5)

        for vs in U:
            vs = sorted(vs)
            if len(vs) > 1:
                for j, v in enumerate(vs):
                    add(v, vs[j - 1], 0 if special else big(len(E)))
        if special:
            add(4, 6, 1)

        @lru_cache(None)
        def pm(on):
            if not on:
                return (frozenset(),)
            a = min(on)
            return tuple(
                M | {e}
                for e, (u, v) in enumerate(E)
                if a in (u, v) and u in on and v in on
                for M in pm(on - {u, v})
            )

        def cost(M):
            return sum(w[e] for e in M)

        def ends(M):
            return {x for e in M for x in E[e]}

        def spec(vs, required=frozenset()):
            return {cost(M) for M in pm(frozenset(vs)) if M >= required}

        # Identity left-right edges are present.  A link i->j is usable iff j reaches i.
        reach = [{i} for i in range(len(B))]
        for i, j, _ in links:
            reach[i].add(j)
        for k in sorted(B):
            for i in sorted(B):
                if k in reach[i]:
                    reach[i] |= reach[k]
        comp = [{j for j in reach[i] if i in reach[j]} for i in sorted(B)]
        allowed = [set() for i in B]
        a = {}
        correction = {}
        for i, j, z in links:
            v = min(U[j]) + z
            assert v in U[j]
            if j in comp[i]:
                allowed[j].add(v)
                (a[v],) = spec(U[j] - {v})
                correction[i, j] = 17 * i if special else big(21 + i) - big(27 + j)
                add(i, v, correction[i, j] - a[v])
            else:
                add(i, v, big(len(E)))
        pm.cache_clear()
        (W,) = spec(V)
        adj = [set() for _ in range(n)]
        for x, y in E:
            adj[x].add(y)
            adj[y].add(x)
        gs = list(range(len(E)))

        def cross(e):
            return E[e][0] in B

        H = {e for e in gs if cross(e)}
        inner = [{e for e in gs if not cross(e) and E[e][0] in U[i]} for i in sorted(B)]

        def outside(D):
            for seq in product(
                *[
                    [e for e in sorted(H) if E[e][0] == i and E[e][1] not in D]
                    for i in sorted(B - D)
                ]
            ):
                if len(ends(seq)) == 2 * len(seq):
                    yield set(seq)

        for d in ds:
            for dd in combinations(range(n), d):
                D = set(dd)
                b = len(D & B)
                if 2 * b > d:
                    continue
                full = pm(frozenset(V - D))
                for R in outside(D):
                    taken = ends(R) | D
                    u = [len(taken & vs) for vs in U]
                    if any(x % 2 == 0 for x in u):
                        continue
                    assert sum(x - 1 for x in u) == d - 2 * b
                    for i in sorted(B):
                        if u[i] + 1 + 2 * b != d + 2:
                            continue
                        K = comp[i]
                        avail = inner[i] - {e for e in inner[i] if ends([e]) & taken}
                        # All deleted left vertices must be linked to distinct internal forced edges.
                        for links0 in product(
                            *[
                                [(e, v) for e in sorted(avail) if adj[v] & ends([e])]
                                for v in sorted(B & D)
                            ]
                        ):
                            L = dict(links0)
                            if len(ends(L)) != 2 * b:
                                continue
                            options = [None] + [
                                (e, v)
                                for e in gs
                                for v in sorted(D - B)
                                if (e in R or not ends([e]) & taken)
                                and not ends([e]) & ends(L)
                                and adj[v] & ends([e])
                            ]
                            for extra in options:
                                F = dict(L)
                                if extra is not None:
                                    F[extra[0]] = extra[1]
                                needed = set(F)
                                incoming = {
                                    e for e in R if E[e][0] in K and E[e][1] in U[i]
                                }
                                inK = {e for e in R if E[e][0] in K}
                                forced = None
                                if K & D:
                                    kind = "relink"
                                    e = next(e for e in L if L[e] in K)
                                    assert allowed[i] & ends([e])
                                    paid = set(L) - {e}
                                else:
                                    paid = set(L)
                                    assert incoming
                                    e = min(incoming)
                                    v = E[e][1]
                                    if len(incoming) >= 2:
                                        kind = "two"
                                        q = E[max(incoming)][1]
                                        assert q in allowed[i] and q not in F.values()
                                        forced = v
                                    else:
                                        P = reach[i]
                                        im = sorted(
                                            idx[E[f][1]] for f in R if E[f][0] in P
                                        )
                                        assert im == sorted(P)
                                        assert all(
                                            idx[E[f][1]] in comp[E[f][0]]
                                            for f in R
                                            if E[f][0] in P
                                        )
                                        assert all(
                                            not U[j] & D and not inner[j] & needed
                                            for j in K - {i}
                                        )
                                        if e in F:
                                            kind = "self"
                                            assert F[e] in U[i] and (
                                                F[e] in allowed[i] or F[e] in adj[v]
                                            )
                                            forced = v
                                        elif needed & inK:
                                            kind = "other"
                                            h = min(needed & inK)
                                            assert F[h] in U[i] & allowed[i]
                                            forced = v
                                        else:
                                            kind = "free"
                                free = kind == "free"
                                notpaid = (needed & inner[i]) - paid
                                assert all(F[h] in U[i] & D for h in notpaid - set(L))
                                rem = U[i] - taken - ends(paid)
                                if kind == "relink":
                                    assert len(U[i]) + 1 - len(rem) == d
                                    vals = spec(rem, notpaid)
                                else:
                                    assert len(U[i]) + 1 - (len(rem) + 2) == d
                                    rem = rem | {v}
                                    vals = set()
                                    for z in allowed[i] & rem:
                                        if forced is not None and z != forced:
                                            continue
                                        vals.update(
                                            x + W - a[z]
                                            for x in spec(rem - {z}, notpaid)
                                        )
                                    if free:
                                        off = sum(correction[j, j] for j in K) - W
                                    else:
                                        off = -(W - a[v])
                                    vals = {x + off for x in vals}
                                vals = {
                                    x + cost(paid) + cost(R - inK if free else R)
                                    for x in vals
                                }
                                for j in sorted(B - {i}):
                                    if not free or j not in K:
                                        vals = {
                                            x + y
                                            for x in vals
                                            for y in spec(
                                                U[j] - taken, needed & inner[j]
                                            )
                                        }
                                exact, parent = set(), set()
                                for M in full:
                                    if not M >= needed:
                                        continue
                                    if M & H == R:
                                        exact.add(cost(M))
                                    if not free:
                                        continue
                                    rg = {f for f in M & H if E[f][0] in K}
                                    if (M & H) - rg == R - inK and sorted(
                                        idx[E[f][1]] for f in rg
                                    ) == sorted(K):
                                        parent.add(cost(M))
                                if not free:
                                    parent = exact
                                assert vals == parent and exact <= vals, (
                                    E,
                                    D,
                                    R,
                                    F,
                                    kind,
                                    vals,
                                    exact,
                                    parent,
                                )
                                stats[kind] += 1
                                if exact and exact != vals:
                                    different[kind] += 1
                                    if special and D == {3, 5} and not F:
                                        print(
                                            "restricted vs free",
                                            sorted(exact),
                                            sorted(vals),
                                        )
        pm.cache_clear()

    def test():
        check((5, 1), [(0, 0, 0), (0, 0, 2), (1, 1, 0)], [2], True)
        for b in (2, 3):
            for h in (3, 5, 7):
                for strong in (False, True):
                    links = [(j, j, 0) for j in range(b)]
                    links += [(0, 0, z) for z in range(1, h)] + [(0, 0, 1)]
                    links += [(1, 0, z) for z in range(h)]
                    if strong:
                        links.append((0, 1, 0))
                    if b == 3:
                        links.extend([(2, 0, 1), (2, 0, h - 1), (2, 1, 0)])
                    check([h] + [1] * (b - 1), links, [2, 4])
        print("proxy branches", stats, "different with nonempty restricted", different)
        assert stats == {
            "self": 15409,
            "other": 4622,
            "free": 30230,
            "relink": 20916,
            "two": 26940,
        }
        assert different == {"free": 2}

    test()


def separators():
    """Check two-vertex separators, parity and the reopening of pinned pairs."""
    from itertools import combinations
    from functools import lru_cache
    from collections import Counter

    stats = Counter()

    def graph(edges, weights):
        @lru_cache(None)
        def f(S):
            if not S:
                return ((frozenset(), 0),)
            v = min(S)
            return tuple(
                (M | {e}, c + weights[e])
                for e in edges
                if v in e[0:2] and e[0] in S and e[1] in S
                for M, c in f(S - set(e[0:2]))
            )

        def spec(S, Z=frozenset()):
            return {c for M, c in f(frozenset(S)) if M.isdisjoint(Z)}

        return f, spec

    def choices(X, k):
        return (frozenset(z) for j in range(k + 1) for z in combinations(sorted(X), j))

    def bicrit(sizes):
        cut = {0, 1}
        X = set(range(2, 2 + sizes[0]))
        Y = set(range(2 + sizes[0], 2 + sum(sizes)))
        V = X | Y | cut
        EX = {(a, b, 0) for a, b in combinations(sorted(X | cut), 2)}
        EX.add((0, 1, 1))
        EY = {(a, b, 0) for a, b in combinations(sorted(Y | cut), 2) if b != 1}
        E = EX | EY
        Wt = {
            e: sum(
                ((-1) ** i) * ((1 << (17 * i + 80)) + 17 * i * i + 2 * i + 1)
                for i in e[:2]
            )
            for e in E
        }
        _, orig = graph(E, Wt)
        (W,) = orig(V)
        (AX,) = orig(X)
        (AY,) = orig(Y)
        virt = (0, 1, 2)
        Wt[virt] = W - AX - AY
        _, L = graph(EX | {virt}, Wt)
        _, R = graph(EY | {virt}, Wt)
        assert L(X | cut) == {W - AY} and R(Y | cut) == {W - AX}
        for D in choices(V, 4):
            if len(D) % 2:
                continue
            for Z in choices(E, 2):
                p = len(D) + 2 * len(Z)
                z1, z2 = Z & EX, Z & EY
                if D <= X and Z <= EX:
                    got = {c + AY for c in L((X | cut) - D, Z)}
                    stats["freeX"] += 1
                elif D <= Y and Z <= EY:
                    got = {c + AX for c in R((Y | cut) - D, Z)}
                    stats["freeY"] += 1
                else:
                    stats["split"] += 1
                    got = set()
                    for A in choices(cut - D, 2):
                        B = cut - D - A
                        d1, d2 = (D & X) | (cut - A), (D & Y) | (cut - B)
                        if len(d1) % 2 or len(d2) % 2:
                            continue
                        w1 = z1 | ({virt} if A == cut else set())
                        w2 = z2 | ({virt} if B == cut else set())
                        assert max(len(d1) + 2 * len(w1), len(d2) + 2 * len(w2)) <= p
                        got.update(
                            x + y
                            for x in L((X | cut) - d1, w1)
                            for y in R((Y | cut) - d2, w2)
                        )
                assert got == orig(V - D, Z)

    def petersen():
        V = set(range(10))
        cycle = {(i, (i + 1) % 5, 0) for i in range(5)}
        spokes = {(i, i + 5, 0) for i in range(5)}
        E = cycle | spokes | {(i + 5, (i + 2) % 5 + 5, 0) for i in range(5)}
        f, val = graph(E, {e: int(e in cycle) for e in E})
        P = f(frozenset(V))
        assert len(P) == 6 and val(V) == {0, 2}
        assert all(sum(e in M for M, _ in P) == 2 for e in E)
        print(
            "Petersen costs",
            sorted(c for _, c in P),
            "half-difference pairing",
            sum(c for _, c in P) // 2,
        )

    def reopen():
        V = set(range(8))
        T = {(0, 1, i) for i in range(5)}
        H = {
            (2, 3, 0),
            (4, 5, 0),
            (6, 7, 0),
            (2, 4, 0),
            (3, 5, 0),
            (3, 6, 0),
            (3, 6, 1),
            (5, 6, 0),
        }
        extra = {(0, 4, 0), (1, 7, 0), (0, 2, 0), (1, 2, 0)}
        E = T | H | extra
        # H complete PM costs all agree modulo 5. Some initially unusable edges matter after deletion.
        cost = {
            e: 5 * ((-1) ** i) * (1 << (167 + 11 * i)) for i, e in enumerate(sorted(E))
        }
        for e in T:
            cost[e] += e[2]
        for e in [(3, 6, 0), (3, 6, 1), (5, 6, 0)]:
            cost[e] += sum(e) % 5
        lift = {e: cost[e] % 5 for e in H}
        S = {0, 1}
        f, w = graph(E, cost)
        _, a = graph(E - H, cost)
        _, b = graph(H, lift)
        assert b(V - S) == {0}
        assert {c % 5 for c in w(V)} == set(range(5))
        for J in choices(extra | T, len(extra | T)):
            byD = {}
            for D in choices(V - S, len(S)):
                if len(D) % 2:
                    continue
                byD[D] = {(x + y) % 5 for x in a(S | D, J) for y in b(V - S - D)}
            truth = {D: set() for D in byD}
            for M, c in f(frozenset(V)):
                if M & J:
                    continue
                D = frozenset(x for e in M if e in extra for x in e[:2] if x not in S)
                truth[D].add(c % 5)
            assert byD == truth
            stats["reopen masks"] += 1

    petersen()
    reopen()
    for pair in ((2, 2), (2, 4), (4, 2)):
        bicrit(pair)
    assert stats == {"split": 46264, "freeX": 1212, "freeY": 909, "reopen masks": 512}
    print(stats)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without -O")
    proxy_ports()
    separators()
