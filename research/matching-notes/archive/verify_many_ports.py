"""Small-graph audit of the many-hole extension of the fixed-root port DAG.

The verifier discovers every relevant second-order barrier by deletion. In the
heavy case it compares *sets of matchings*, including parallel edge identities,
before looking at any scalar prices. Run with python3 -B verify_many_ports.py.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from graphlib import TopologicalSorter
from itertools import combinations, product
from random import Random


def check(n, edges, samples, stats):
    V = frozenset(range(n))
    E = tuple(edges)
    adj = [[] for _ in V]
    for i, (v, w, price) in enumerate(E):
        assert v != w
        adj[v].append((w, i, price))
        adj[w].append((v, i, price))

    @lru_cache(None)
    def extrema(U):
        if not U:
            return (0, 0)
        u = min(U)
        rows = []
        for v, _, w in adj[u]:
            if v in U:
                sub = extrema(U-{u, v})
                if sub is not None:
                    rows.append((w+sub[0], w+sub[1]))
        if rows:
            return min(a for a, b in rows), max(b for a, b in rows)
        return None

    def span(U):
        lo, hi = extrema(U)
        return hi-lo

    @lru_cache(None)
    def match(U):
        if not U:
            return (frozenset(),)
        u = min(U)
        return tuple(M | {e} for v, e, _ in adj[u] if v in U
                     for M in match(U-{u, v}))

    @lru_cache(None)
    def parts(U, usable=False):
        # A usable edge is one occurring in some PM of U.
        unseen = set(U)
        result = []
        while unseen:
            todo = [unseen.pop()]
            for u in todo:
                for v, _, _ in adj[u]:
                    if v in unseen and (not usable or extrema(U-{u, v}) is not None):
                        unseen.remove(v)
                        todo.append(v)
            result.append(frozenset(todo))
        return tuple(result)

    @lru_cache(None)
    def critical(U):
        return all(extrema(U-{v}) is not None for v in U)

    @lru_cache(None)
    def tight(U, a, b):
        # Tutte obstruction in U-a-b lifts to a tight set in the even U.
        for k in range(len(U)//2-1):
            for rest in combinations(U-{a, b}, k):
                T = frozenset(rest) | {a, b}
                if sum(len(W) % 2 for W in parts(U-T)) == len(T):
                    return T
        return None

    if not all(extrema(V-{a, b}) is not None for a, b in combinations(V, 2)):
        return False
    K = span(V)
    stats["graphs"] += 1
    stats["K=0"] += K == 0
    cuts = defaultdict(list)
    for t in range(2, n//2):
        for subset in combinations(V, t):
            P = frozenset(subset)
            even = tuple(U for U in parts(V-P) if len(U) % 2 == 0)
            odd = tuple(U for U in parts(V-P) if len(U) % 2)
            if len(odd) != t-2 or len(even) < 2:
                continue
            assert all(extrema(U) is not None for U in even)
            fc = all(critical(U) for U in odd)
            stats["barriers"] += 1
            stats["refined barriers"] += fc
            for A in even:
                for B in even:
                    if A != B:
                        for x, y in product(A, B):
                            cuts[x, y].append((P, even, odd, fc, A, B))

    for x, y in combinations(V, 2):
        if (x, y) not in cuts:
            assert span(V-{x, y}) <= 3*K
            stats["certificate pairs"] += 1
        else:
            assert any(item[3] for item in cuts[x, y])
            stats["separated pairs"] += 1

    @lru_cache(None)
    def rank(z):
        # p precedes x when a single opening moves the hole from x to p.
        pred = {x: set() for x in V-{z}}
        for x in pred:
            for P, _, _, _, A, _ in cuts.get((x, z), ()):
                pred[x].update(p for p in P if extrema(A-{x} | {p}) is not None)
        order = list(TopologicalSorter(pred).static_order())
        return {v: i for i, v in enumerate(order)}

    def heavy(D, z, x, A, P, truth):
        # B has all d-1 other holes. Discard the closed part of the child.
        result = set()
        owner = {v: W for W in parts(V-D, True) for v in W}
        rho = rank(z)
        for p in P:
            T = (A-{x}) | {p}
            if extrema(T) is None:
                continue
            child = (D-{x}) | {p}
            assert len(child) == len(D) and z in child and x != z
            assert sum(rho[v] for v in child-{z}) < sum(rho[v] for v in D-{z})
            stats["decreasing moves"] += 1
            if extrema(V-child) is None:
                stats["infeasible children"] += 1
                continue
            for M in match(V-child):
                assert not any((E[e][0] in A) != (E[e][1] in A) for e in M)
                stats["closed child witnesses"] += 1
            groups = parts(V-child, True)
            closed = tuple(W for W in groups if W <= A)
            assert frozenset().union(*closed) == A
            assert all(W <= A or W.isdisjoint(A) for W in groups)
            opening = parts(T, True)
            factors = opening+tuple(W for W in groups if W.isdisjoint(A))
            assert frozenset().union(*factors) == V-D
            assert sum(map(len, factors)) == len(V-D)
            assert all(W <= owner[min(W)] for W in factors)
            stats["split closures"] += len(closed) > 1
            stats["variable discarded"] += span(A) > 0
            stats["split openings"] += len(opening) > 1
            stats["merged factors"] += len(factors) > len(parts(V-D, True))
            branch = {frozenset().union(*choices)
                      for choices in product(*(match(W) for W in factors))}
            assert branch <= truth
            result.update(branch)
        assert result == truth
        stats["heavy cases"] += 1
        stats["heavy d="+str(len(D))] += 1
        stats["reconstructed matchings"] += len(result)

    def regular(D, even, odd, fc, M):
        d = len(D)
        for U in even+odd:
            ends = [a if a in U else b for e in M for a, b, _ in (E[e],)
                    if (a in U) != (b in U)]
            u = len(D & U)+len(ends)
            assert u % 2 == len(U) % 2
            if len(U) % 2 == 0:
                assert u <= d
                if u != d:
                    continue
                assert len(ends) >= 2
                stats["even equality"] += 1
                stats["even equality d="+str(d)] += 1
                stats["more than two crossings"] += len(ends) > 2
                for a, b in combinations(sorted(ends), 2):
                    if extrema(U-{a, b}) is None:
                        assert tight(U, a, b)
                        stats["tight pair"] += 1
                    else:
                        assert span(U-{a, b}) <= K
                        stats["bounded pair"] += 1
            else:
                assert u <= d-1
                if u != d-1:
                    continue
                assert ends
                stats["odd equality"] += 1
                stats["refined odd equality"] += fc
                stats["refined odd equality d="+str(d)] += fc
                for v in ends:
                    if extrema(U-{v}) is None:
                        assert not critical(U) and not fc
                        stats["unrefined empty"] += 1
                    else:
                        assert span(U-{v}) <= K
                        stats["bounded odd endpoint"] += 1

    for D, z in samples:
        D = frozenset(D)
        d = len(D)
        assert z in D and d in (4, 6)
        stats["samples d="+str(d)] += 1
        truth = set(match(V-D))
        stats["feasible d="+str(d)] += bool(truth)
        for x, y in combinations(sorted(D-{z}), 2):
            for P, even, odd, fc, A, B in cuts.get((x, y), ()):
                if len(D & A) == d-1:
                    heavy(D, z, y, B, P, truth)
                elif len(D & B) == d-1:
                    heavy(D, z, x, A, P, truth)
                else:
                    for M in truth:
                        regular(D, even, odd, fc, M)
                        stats["regular witnesses"] += 1
                        stats["refined witnesses"] += fc
    return True


def test():
    rng = Random(20261219)
    stats = Counter()

    def run(n, pairs, special=(), random_cases=6, zero=False):
        shifts = [rng.randrange(-10**35, 10**35) for _ in range(n)]
        edges = [(a, b, shifts[a]+shifts[b]+(0 if zero else rng.randrange(-9, 10)))
                 for a, b in pairs]
        samples = list(special)
        for d in (4, 6):
            for _ in range(random_cases):
                D = rng.sample(range(n), d)
                samples.append((D, D[0]))
        return check(n, edges, samples, stats)

    # Three positive vertices. The middle of the three-point path is a real
    # crossing endpoint but its deletion has empty spectrum before refinement.
    pairs = [(i, j) for i, j in combinations(range(10), 2) if i < 3]
    pairs += [(3, 4), (5, 6), (7, 8), (8, 9)]
    assert run(10, pairs, [([3, 4, 5, 6], 3)])
    assert stats["unrefined empty"]

    # Odd critical blocks, a four-cycle with a tight pair, and paths whose
    # usable components split after opening or when closed.
    for r, a, b, c in ((3, 4, 2, 1), (3, 4, 4, 1), (3, 4, 6, 1),
                       (3, 2, 2, 5), (4, 4, 2, 1)):
        n = r+a+b+c+r-3
        A, B = list(range(r, r+a)), list(range(r+a, r+a+b))
        C = list(range(r+a+b, r+a+b+c))
        pairs = [(i, j) for i, j in combinations(range(n), 2) if i < r]
        pairs += list(zip(A, A[1:]))+list(combinations(B, 2))+list(combinations(C, 2))
        pairs.append((A[0], A[1]))
        special = []
        if a == 4:
            special.append(([A[0], A[2], *B[:2]], B[0]))
        if b >= 4:
            special.append(([A[1], *B[:3]], B[0]))
        if b >= 6:
            special.append(([A[1], *B[:5]], B[0]))
        if c == 5:
            special.append((A+B+C[:2], B[0]))
        if r == 4:
            special.append(([A[0], B[0], *C, n-1], n-1))
        assert run(n, pairs, special)
    for n in (8, 10, 12):
        for j in range(18):
            pairs = [(a, b) for a, b in combinations(range(n), 2) if rng.random() < .55]
            run(n, pairs, zero=(j == 0))
        for j in range(12):
            pairs = list(combinations(range(4), 2))
            for i in range(4, n, 2):
                p, q = rng.sample(range(i), 2)
                pairs.extend(((i, i+1), (i, p), (i, q), (i+1, p), (i+1, q)))
            assert run(n, pairs, zero=(j == 0))
    for d in (4, 6):
        for prefix in ("heavy", "even equality", "refined odd equality"):
            assert stats[prefix+" d="+str(d)]
    for key in ("tight pair", "bounded pair", "refined odd equality",
                "more than two crossings", "split openings", "split closures",
                "merged factors", "variable discarded", "reconstructed matchings"):
        assert stats[key], key
    print(dict(stats))


if __name__ == "__main__":
    test()
