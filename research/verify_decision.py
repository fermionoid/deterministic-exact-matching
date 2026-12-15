"""Compare the direct general-graph procedure with independent enumeration.

Use Python 3.10 or later and NetworkX 3.x with assertions enabled. The
oracle is exponential and is used on the small weighted descriptions.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from random import Random
from time import monotonic

import decision as d
from decision_cases import (
    lift,
    board_graph,
    triple_blocks,
    petstar,
    pet,
    grid,
    digit_grid,
    stacked,
    flip_digits,
    crossing,
    optional,
    regular,
    expanded_rows,
    translated,
    shifted,
    ring,
)


def table(n, E, weights=None):
    """Reference enumeration, also tracking the signed sum modulo no prime."""
    inc = [[] for _ in range(n)]
    if weights is None:
        weights = [1] * len(E)
    for j, (a, b, t) in enumerate(E):
        if a > b:
            a, b = b, a
        inc[a].append((b, t, weights[j]))

    @lru_cache(None)
    def count(U):
        if not U:
            return {0: (1, 1)}
        first = U & -U
        rest = U ^ first
        result = {}
        for a, w, f in inc[first.bit_length() - 1]:
            if not rest >> a & 1:
                continue
            sg = -1 if (rest & ((1 << a) - 1)).bit_count() % 2 else 1
            for cost, (ways, term) in count(rest ^ (1 << a)).items():
                k = cost + w
                r, t = result.get(k, (0, 0))
                result[k] = r + ways, t + sg * f * term
        return result

    scores = count((1 << n) - 1)
    count.cache_clear()
    return scores


def valid(q, S):
    return (
        len(S) == len(set(S))
        and sorted(x for i in S for x in q["edges"][i][:2]) == list(range(q["n"]))
        and sum(q["edges"][i][2] for i in S) == q["r"]
    )


def sample(family, i):
    rng = Random(445501 + i)
    if family == "four":
        E = []
        for a, b in combinations(range(4), 2):
            j = i % 4
            i //= 4
            if j & 1:
                E.append((a, b, 0))
            if j & 2:
                E.append((a, b, 1))
        return 4, E
    if family == "six":
        return 6, [(a, b, (i >> j) & 1) for j, (a, b) in enumerate(combinations(range(6), 2))]
    if family in ("general", "signed", "pfaffian", "shadow"):
        n = 2 * rng.randint(2, 6)
        E = []
        prob = rng.uniform(0.18, 0.86)
        for a, b in combinations(range(n), 2):
            if rng.random() < prob or (a % 2 == 0 and b == a + 1 and i % 3):
                for j in range(1 + int(rng.random() < 0.11)):
                    w = rng.randint(-3, 5) if family == "signed" else rng.randrange(2)
                    E.append((a, b, w))
        rng.shuffle(E)
        return n, E
    if family == "erase":
        r = Random(173 + i)
        m = r.randint(4, 6)
        pairs = list(permutations(range(m)))
        A = [[0 if i == j else None for j in range(m)] for i in range(m)]
        choices = [(x, y) for x in range(m) for y in range(m) if x != y]
        r.shuffle(choices)
        for x, y in choices:
            f = set()
            for p in pairs:
                if p[x] == y and all(j == x or A[j][v] is not None for j, v in enumerate(p)):
                    f.add(-sum(A[j][v] for j, v in enumerate(p) if j != x))
            allow = [d for d in range(-4, 5) if d not in f]
            if allow:
                A[x][y] = r.choice(allow)
        q = r.randrange(m)
        A[q][q] = None
        return 2 * m, board_graph(A)
    if family == "blocks":
        q = rng.choice((2, 3, 4))
        a = rng.choice((2, 3, 4))
        n = q * a
        options = rng.sample(range(10), 3)
        board = [
            [options[0 if x == y else 1 if x // a == y // a else 2] for y in range(n)]
            for x in range(n)
        ]
        return 2 * n, board_graph(board)
    if family == "cycles":
        s = rng.randint(3, 6)
        n = 2 * s
        E = [(2 * j, 2 * j + 1, x) for j in range(s) for x in (0, rng.randint(2, 13))]
        return n, E
    raise ValueError(family)


def runner(family, start, stop):
    stats = Counter()
    examples = {}
    for i in range(start, stop):
        n, E = sample(family, i)
        stats["cases"] += 1
        if family == "pfaffian":
            if not E:
                continue
            rng = Random(i)
            f = [rng.randint(-41, 41) for _ in E]
            r = table(n, E, f)
            points = tuple(d._edge(a, b, t, (j,)) for j, (a, b, t) in enumerate(E))
            V = frozenset(range(n))
            factors = dict(zip(points, f))
            all_coefs = d.all_coefficients(V, points, factors, n // 2, 101, Counter())
            for k in range(n // 2 + 1):
                value = d.signed(V, points, factors, k, 101, Counter())
                assert value == all_coefs[k]
                assert value == r.get(k, (0, 0))[1] % 101
                stats["coefficients"] += 1
                if value:
                    ids = d.recover(V, points, factors, k, 101, Counter())
                    assert valid(dict(n=n, edges=E, r=k), ids)
                    stats["recoveries"] += 1
            continue
        truth = table(n, E)
        if family == "shadow":
            if not truth:
                continue
            edges = tuple(d._edge(a, b, t, (j,)) for j, (a, b, t) in enumerate(E))
            V = frozenset(range(n))
            for rep in range(2):
                side = Random(4141 + i + 523 * rep).choices(range(-5, 6), k=len(E))
                M = 1 + n
                jointly = table(n, [(u, v, t + M * s) for (u, v, t), s in zip(E, side)])
                pts = {(k % M, k // M) for k in jointly}
                for t in range(min(truth), max(truth) + 1):
                    lo = S = None
                    for sense in (1, -1):
                        v, found = d.strip(V, edges, side, t, sense)
                        stats["strips"] += 1
                        if found is not None:
                            assert d.val(edges, found) == t
                        else:
                            from fractions import Fraction

                            hs = [
                                Fraction(sense * (y * (z - t) + u * (t - x)), z - x)
                                for x, y in pts
                                for z, u in pts
                                if x <= t <= z and x < z
                            ]
                            hs.extend(Fraction(sense * y) for x, y in pts if x == t)
                            assert -(-min(hs) // 1) == v
                        if sense == 1:
                            lo = v
                        else:
                            S = -v
                    ok = d.allowed_tags(V, edges, t, side, lo, S)
                    assert {a for b, a in pts if b == t} <= set(ok)
            continue
        shift = 0
        if family in ("signed", "erase", "blocks", "cycles"):
            n, E, shift = lift(n, E)
        if family == "erase":
            assert 0 not in truth
            targets = [shift]
        elif family in ("blocks", "cycles", "signed"):
            if not truth:
                targets = [0]
            else:
                lo, hi = min(truth), max(truth)
                gap = [k for k in range(lo, hi + 1) if k not in truth]
                targets = [shift + Random(i).choice(gap or sorted(truth))]
        else:
            targets = range(n // 2 + 1)
        for t in targets:
            query = dict(n=n, edges=E, r=t)
            expected = t - shift in truth
            result = d.solve(query, exact=False)
            stats["queries"] += 1
            if result["verdict"] == "unknown":
                stats["unknown"] += 1
                examples.setdefault("ambiguous", i)
                result = d.solve(query)
                stats["max_nodes"] = max(stats["max_nodes"], result["stats"]["nodes"])
            assert result["verdict"] == ("yes" if expected else "no"), (query, expected, result)
            if expected:
                assert valid(query, result["witness"])
            stats[result["verdict"]] += 1
            for k in (
                "degree_lattice",
                "nonzero",
                "derivative",
                "projection_cutoff",
                "discarded",
                "pinned_witness",
                "switches",
                "splits",
            ):
                if result["stats"].get(k):
                    stats["used_" + k] += 1
    return dict(stats), examples


def middle(S):
    if len(S) < 2:
        return None
    low, high = min(S), max(S)
    return min(
        (t for t in range(low + 1, high) if t not in S),
        key=lambda t: abs(2 * t - low - high),
        default=None,
    )


def make(family, i):
    r = Random(311911 + i)
    if family == "gap":
        A = (
            (42, 49, 51, 66, 97, 106, 131, 136, 142),
            (41, 44, 45, 55, 80, 128, 137, 140, 142),
        )[i]
        n = 2 * len(A)
        E = [(2 * j, 2 * j + 1, w) for j, k in enumerate(A) for w in (0, k)]
    elif family == "subset":
        n = 2 * r.randrange(7, 12)
        lim = r.randrange(14, 112)
        E = [(j, j + 1, w) for j in range(0, n, 2) for w in (0, r.randint(1, lim))]
    elif family == "duty":
        m = r.randrange(6, 10)
        s = r.randrange(2, m - 1)
        A = r.sample(range(1, 42), m)
        n = 2 * m
        E = [(u, v + m, A[u] if v < s else 0) for u in range(m) for v in range(m)]
    elif family == "random":
        n = 2 * r.randrange(4, 7)
        lim = r.randrange(6, 23)
        E = [
            (u, v, r.randint(0, lim))
            for u, v in combinations(range(n), 2)
            if (u % 2 == 0 and u + 1 == v) or r.random() < 0.55
        ]
    elif family == "symmetric":
        m = r.randrange(5, 10)
        n = 2 * m
        L = r.sample(range(11), 3)
        A = [r.choice(L) for _ in range(m)]
        E = [(u, v + m, A[(u - v) % m]) for u in range(m) for v in range(m)]
    elif family == "full":
        n = 24
        E = board_graph(triple_blocks())
    else:
        raise ValueError(family)
    t = 43 if family == "full" else middle(table(n, E))
    return n, E, t


def veil(i):
    # Extra options have the same residue. This deliberately conceals
    # the coarse geometry of the underlying assignment spectrum.
    r = Random(161031 + i)
    n = r.randrange(5, 9)
    kind = i % 4
    for _ in range(40):
        if kind in (0, 1):
            g = r.sample(range(0, 9), 3)
            x = [
                [r.choice(g) if x == y or r.random() < 0.84 else None for x in range(n)]
                for y in range(n)
            ]
        elif kind == 2:
            row = [r.randrange(10) for j in range(n)]
            x = [[row[(x - y) % n] for x in range(n)] for y in range(n)]
        else:
            x = [
                [r.randrange(9) if x == y or r.random() < 0.6 else None for x in range(n)]
                for y in range(n)
            ]
        W = board_graph(x)
        A = table(2 * n, W)
        k = middle(A)
        if k is None:
            continue
        # Exclude every attainable residue.
        choices = [d for d in range(3, 20) if all((a - k) % d for a in A)]
        p = r.choice(choices) if choices else (max(A) - min(A) + 1)
        E = list(W) + [(a, b, z + p) for a, b, z in W if kind == 0 or r.random() < 0.84]
        r.shuffle(E)
        return 2 * n, E, k + p * (n // 2)
    return 2 * n, W, None


def hard(family, start, stop):
    counts = Counter()
    examples = {}
    for i in range(start, stop):
        counts["cases"] += 1
        if family in ("seam", "chain"):
            q = petstar(i + 5) if family == "seam" else pet(i + 4, True)
            z = d.solve(q, exact=False)
            assert z["verdict"] != "yes"
            counts[z["verdict"]] += 1
            examples["binary" + str(i)] = [q["n"], len(q["edges"]), q["r"], z["stats"]]
            continue
        if family == "grid":
            n, E, t = grid()
        elif family == "veil":
            n, E, t = veil(i)
        else:
            n, E, t = make(family, i)
        if t is None:
            continue
        counts["targets"] += 1
        S = table(n, E)
        assert t not in S and min(S) < t < max(S)
        ts = monotonic()
        # On these independently certified negative instances no nonzero
        # Pfaffian is possible. Test the geometric part on the weighted core.
        stats = Counter()
        F = d._dedup(d._edge(x, y, k, (j,)) for j, (x, y, k) in enumerate(E))
        state, res = d._gaps(frozenset(range(n)), F, t, 2147483647, stats, False, True)
        assert state in ("unknown", "reject")
        counts[state] += 1
        if state == "unknown":
            examples.setdefault("ambiguous", i)
        if family in ("gap", "full", "grid"):
            N, edges, h = lift(n, E)
            obj = d.solve(dict(n=N, edges=edges, r=t + h), exact=False)
            assert obj["verdict"] != "yes"
            counts["on_binary_" + obj["verdict"]] += 1
            examples["binary" + str(i)] = [N, len(edges), t + h, obj["stats"]]
        counts["max_ms"] = max(counts["max_ms"], int(1000 * (monotonic() - ts)))
        counts["projections"] += stats["projections"]
        for name in (
            "charge_cutoff",
            "profile_cutoff",
            "tag_cell_cutoff",
            "projection_cutoff",
            "tag_cell_discarded",
            "discarded",
        ):
            if stats.get(name):
                counts[name] += 1
    return dict(counts), examples


def checks(n, E, i):
    """Expose every genuine edge at every total in a weighted small graph."""
    rng = Random(i + 9837)
    weights = [(a, b, rng.randint(0, 5)) for a, b, c in E] if i % 2 else E
    V = frozenset(range(n))
    F = tuple(d._edge(a, b, c, (j,)) for j, (a, b, c) in enumerate(weights))
    true = table(n, weights)
    counts = Counter()
    if not true:
        return dict()
    allcosts = []
    for j, e in enumerate(F):
        W, _ = d._without(V, F, e)
        offset = {v: i for i, v in enumerate(sorted(W))}
        leftover = [(offset[u], offset[v], w) for u, v, w in weights if u in W and v in W]
        allcosts.append({z + e.value for z in table(n - 2, leftover)})
    for x in (-1, 1):
        M = d.optimize(V, F, [x * e.value for e in F])
        for t in true:
            used = {e for e, labels in zip(F, allcosts) if t in labels}
            keep = d.closed_walk_filter(V, F, t, M, counts)
            assert keep and used <= set(keep)
            counts["supported_edge_tests"] += len(used)
    for t in true:
        used = {e for e, labels in zip(F, allcosts) if t in labels}
        state, z = d.endpoint_filter(V, F, t, counts, 0)
        assert state == "unknown" and used <= set(z)
        counts["charge_checks"] += len(used)
        assert not d._residue_proof(V, F, t, counts)
        counts["residue_checks"] += 1
    return dict(counts)


def check_price_reduction(i):
    # Enumerate all totals including failures after coalescing choices.
    from random import Random

    rng = Random(620491 + i)
    size = 2 * rng.randint(2, 4)
    dense = rng.uniform(0.26, 0.61)
    E = []
    for a, b in combinations(range(size), 2):
        if (a % 2 == 0 and b == a + 1) or rng.random() < dense:
            start = rng.randrange(4)
            for x in rng.sample(range(5), rng.randint(1, 3)):
                E.append((a, b, start + 2 * x))
    truth = table(size, E)
    F = tuple(d._edge(x, y, w, (j,)) for j, (x, y, w) in enumerate(E))
    stats = Counter()
    for t in range(min(truth), max(truth) + 1):
        state, item = d.cheaper_options(frozenset(range(size)), F, t, 2147483647, stats)
        stats["exhaustive_labels"] += 1
        if state == "reject":
            assert t not in truth
        if state == "accept":
            assert t in truth and valid(dict(n=size, edges=E, r=t), item)
        stats["reduction_" + state] += 1
    return stats


def check_prices_and_walks(i):
    # Independent direct enumeration of feasible weights and of every
    # projected gain on a small weighted graph, including nonbipartite ones.
    n, E = sample("general", i)
    rng = Random(i + 914705)
    E = [(a, b, rng.choice((0, 1, 1, 2, 6, 8, 12))) for a, b, c in E]
    V = frozenset(range(n))
    F = tuple(d._edge(a, b, w, (j,)) for j, (a, b, w) in enumerate(E))
    T = table(n, E)
    counts = Counter()
    if not T or not n:
        return counts
    pot = d.potentials(V, F)
    parts = d._bipartition(V, tuple((e.u, e.v) for e in F))
    upper, first = d.price_bound(V, F, pot, parts)
    for s in T:
        assert 2 * s >= first and (upper >> (2 * s - first)) & 1
        counts["price_totals"] += 1
    signed = [rng.randrange(-10, 9) for _ in E]
    A = table(n, [(u, v, c) for (u, v, w), c in zip(E, signed)])
    for sign in (-1, 1):
        M = d.optimize(V, F, [sign * w for w in signed])
        changes, origin = d._walk_changes(V, F, M, signed, counts)
        b = sum(signed[j] for j in M)
        for a in A:
            assert a - b + origin >= 0 and (changes >> (a - b + origin)) & 1
            counts["walk_totals"] += 1
    for s in range(min(T), max(T) + 1):
        tag, wit = d.centered_layers(V, F, s, pot, counts)
        if tag == "accept":
            assert s in T and valid(dict(n=n, edges=E, r=s), wit)
        if tag == "reject":
            assert s not in T
        counts["projected_" + tag] += 1
    return counts


def check_rings(i):
    from joint_counts import rings, three
    from itertools import product

    if i < 2:
        box = three(i)
        p, U = box.periods, box.sizes
    else:
        rng = Random(i + 8028791)
        b = rng.randrange(1, 5)
        p = [rng.randrange(2, 9) for _ in range(b)]
        U = [rng.randrange(1, 5) for _ in range(b)]
    q = rings(p, U, shuffle=i * 29 + 4)
    costs = {
        sum(x * y for x, y in zip(p, z, strict=True))
        for z in product(*(range(u + 1) for u in U))
    }
    V = frozenset(range(q["n"]))
    E = tuple(d._edge(x, y, w, (j,)) for j, (x, y, w) in enumerate(q["edges"]))
    counts = Counter()
    if i < 2:
        assert q["r"] not in costs and {q["r"] - 1, q["r"] + 1} <= costs
    if q["n"] <= 16:
        assert set(table(q["n"], q["edges"])) == costs
        counts["enumerated_graphs"] += 1
    # Use the two first-stage tests alone. Verify every positive on the
    # permuted graph, independently of the arithmetic description.
    for s in range(q["n"] // 2 + 1):
        status, witness = d.price_probe(V, E, s, Counter())
        assert status == ("accept" if s in costs else "reject")
        if s in costs:
            assert valid(dict(q, r=s), witness)
        counts[status] += 1
    return counts


def check_projection(i):
    from joint_counts import three, hadamard, certificate
    from itertools import product

    rng = Random(872953 + i)
    h = rng.randrange(8)
    dim = 1 + i % 4
    box = three(h) if dim == 1 and i % 8 == 0 else hadamard(dim, h)
    counts = Counter()
    if len(box.periods) == 3:
        for U in (box.sizes, box.free):
            target = sum(x * y for x, y in zip(box.periods, U, strict=True)) // 2
            A = {
                sum(x * y for x, y in zip(box.periods, z, strict=True))
                for z in product(*(range(u + 1) for u in U))
            }
            assert target not in A and {target - 1, target + 1} <= A
            counts["exhaustive_boxes"] += 1
    for active in range(dim + 1):
        rows = []
        for n in box.free:
            fixed = tuple(rng.randrange(-100, 101) for _ in range(dim - active))
            rows.append(
                [
                    fixed + tuple(rng.randrange(-100, 101) for _ in range(active))
                    for _ in range(n)
                ]
            )
        z, x = certificate(box, rows)
        assert any(u < 0 or u > 1 for group in z for u in group)
        assert any(0 < u < 1 for group in x for u in group)
        counts["equal_projections"] += 1
    return counts


def check_agreement(i):
    import agreement

    rng = Random(5228066 + i)
    n, E = sample("general", i)
    edges = [(a, b, rng.randrange(7)) for a, b, c in E]
    A = table(n, edges)
    stats = Counter()
    if n:
        F = tuple(d._edge(x, y, w, (j,)) for j, (x, y, w) in enumerate(edges))
        V = frozenset(range(n))
        pot = d.potentials(V, F)
        parts = d._bipartition(V, tuple((e.u, e.v) for e in F))
        for t in range(3 * n + 1):
            state, S = agreement.filter_choices(V, F, t, pot, parts, 6, stats)
            if state == "accept":
                assert t in A and valid(dict(n=n, edges=edges, r=t), S)
            elif state == "reject":
                assert t not in A
            stats["answer_" + state] += 1
    return stats


def check_shared(i):
    from agreement import assignment, separate
    from decision_cases import shared_columns

    rng = Random(19458 + i)
    H = rng.randint(1, 6)
    items = [rng.randint(1, 17) for _ in range(rng.randint(3, 12))]
    n, E = shared_columns(items, H, i)
    pairs = tuple((u, v) for u, v, w in E)
    costs = tuple(w for u, v, w in E)
    L, R = d._bipartition(frozenset(range(n)), pairs)
    slots = set()
    for k in range(min(H, len(items)) + 1):
        for S in combinations(items, k):
            slots.add(sum(items) - sum(S))
    if n <= 16:
        assert set(table(n, E)) == slots
    counts = Counter()
    for t in range(sum(items) + 1):
        sides = (L, R) if t % 2 else (R, L)
        P, recover = assignment(*sides, pairs, costs, t)
        z = separate(P, 6)
        P.check(z)
        assert z.rounds <= 2
        if t in slots:
            assert z.status == "hit" and valid(dict(n=n, edges=E, r=t), recover(z.choices))
        else:
            assert z.status in ("empty", "cut")
        counts[z.status] += 1
    return counts


def check_balancing(i):
    from agreement import Paths
    from itertools import product

    rng = Random(81512 + i)
    n = rng.randint(2, 6)
    m = rng.randint(2, 4)
    menus = [
        [
            (rng.randrange(-3, 4), rng.randrange(m), rng.choice((-1, 1)))
            for _ in range(rng.randint(1, 3))
        ]
        for _ in range(n)
    ]
    need = [rng.randint(-1, 1) for _ in range(m)]
    t = rng.randint(-4, 4)
    P = Paths(menus, t, need)
    diffs = set()
    for a in product(*menus):
        if sum(x for x, j, sign in a) != t:
            continue
        diffs.add(tuple(sum(sign for x, j, sign in a if j == h) - need[h] for h in range(m)))
    stats = Counter()
    if not diffs:
        assert P.probe(1).status == "empty"
        stats["empty_oracle"] += 1
        return stats
    K = None
    for price in product((-1, 0, 1), repeat=m):
        true = min(sum(a * b for a, b in zip(d, price)) for d in diffs)
        assert P.best(price)[0] == true
        stats["linear_prices"] += 1
        if true > 0:
            norm = sum(a * a for a in price)
            K = norm if K is None else min(K, norm)
    B = max(sum(a * a for a in d) for d in diffs)
    z = P.probe((K if K is not None else 1) * B + 1)
    P.check(z)
    if K is not None:
        assert z.status == "cut"
        stats["bounded_separator"] += 1
    if z.status == "mixture":
        stats["mixtures"] += 1
    return stats


def check_local_prices(i):
    from local_prices import check_trial, Routes

    c = Counter()
    c["opposite_errors"] = int(check_trial(i) > 0)
    m, b = 2 + i % 6, 1 + i % 4
    G = Routes(m, b)
    rng = Random(81928 + i)
    blocks = [j // b for j in range(2 * G.n)]
    rng.shuffle(blocks)
    piv = G.pivots(blocks)
    for x in range(m):
        for y in range(m):
            if x == y:
                continue
            z = G.choose(x, y, [0] * m, piv)
            assert G.check(z, blocks) == (x + m - 1 - y, {})
            c["exit_pairs"] += 1
    if i in (0, 12, 24):
        g = Routes(2 + i // 12, 1)
        q = g.input()
        A = set(table(q["n"], q["edges"]))
        assert A == set(range(2 * g.m - 1)) - {g.m - 1}
        c["enumerated_routes"] += 1
    return c


def run(family, start, stop):
    if family.startswith("hard_"):
        return hard(family[5:], start, stop)
    if family.startswith("verify_"):
        return runner(family[7:], start, stop)
    out = Counter()
    ex = {}
    for i in range(start, stop):
        out["cases"] += 1
        if family == "agreement":
            out.update(check_agreement(i))
        elif family == "shared":
            out.update(check_shared(i))
        elif family == "pricing":
            out.update(check_balancing(i))
        elif family == "local_sums":
            out.update(check_local_prices(i))
        elif family == "signed_projection":
            out.update(check_prices_and_walks(i))
        elif family == "ring_boxes":
            out.update(check_rings(i))
        elif family == "joint":
            out.update(check_projection(i))
        elif family == "torus":
            from decision_cases import generate

            q = generate(("gated", "separate")[i])
            for s in (q["r"], q["r"] - 1, q["r"] + 1):
                Q = dict(q, r=s)
                ans = d.solve(Q, exact=False)
                assert ans["verdict"] == ("no" if s == q["r"] else "yes")
                if s != q["r"]:
                    assert valid(Q, ans["witness"])
                out[ans["verdict"]] += 1
        elif family == "residual":
            if i == 0:
                n, E, t = regular()
                A = table(n, E)
            else:
                n, E, t, compact = expanded_rows(i + 2)
                A = table(18, compact)
            assert t not in A
            N, L, h = lift(n, E)
            ans = d.solve(dict(n=N, edges=L, r=t + h), exact=False)
            assert ans["verdict"] == "no"
            out["no"] += 1
            ex[str(i)] = [N, len(L), t + h, ans["stats"]]
        elif family == "prices":
            out.update(check_price_reduction(i))
        elif family == "filters":
            out.update(checks(*sample("general", i), i))
        elif family == "bulk":
            # Subsets of proper matchings known to be present
            n, E = sample("general", i)
            n1, edges, k = lift(n, [(a, b, 2 * w - 1) for a, b, w in E])
            for t in table(n, E):
                q = dict(n=n1, r=k + 2 * t - n // 2, edges=edges)
                z = d.solve(q, exact=False)
                assert z["verdict"] != "no"
                if z["verdict"] == "yes":
                    assert valid(q, z["witness"])
                out[z["verdict"]] += 1
        elif family.startswith("winds_"):
            g = ring(family[6:], i)
            if g:
                n, E, t, meta = g
                F = tuple(d._edge(x, y, v, (j,)) for j, (x, y, v) in enumerate(E))
                V = frozenset(range(n))
                M = d.optimize(V, F, [e.value for e in F])
                assert d.val(F, M) == 0
                test = d.closed_walk_filter(V, F, t, M, out)
                assert test is None
        elif family.startswith("digits_"):
            if family == "digits_optional":
                item = optional(i)
            elif family == "digits_layers":
                item = stacked(i)
            elif family == "digits_translated":
                item = translated(i)
            elif family == "digits_cross":
                item = crossing(i)
            elif family == "digits_shift":
                item = shifted(i)
            elif family == "digits_single":
                item = digit_grid(i)
            else:
                item = flip_digits(i, int(family[-1]))
            n, E, t = item[:3]
            S = table(n, E)
            assert t not in S
            size, arcs, delta = lift(n, E)
            query = dict(n=size, edges=arcs, r=t + delta)
            answer = d.solve(query, exact=False)
            assert answer["verdict"] != "yes"
            out[answer["verdict"]] += 1
            out["max_order"] = max(out["max_order"], size)
            if answer["verdict"] == "unknown":
                ex.setdefault("ambiguous", i)
        else:
            raise ValueError(family)
    return dict(out), ex


RANGES = {
    "verify_four": 4096,
    "verify_six": 32768,
    "verify_general": 1800,
    "verify_signed": 360,
    "verify_shadow": 460,
    "verify_pfaffian": 600,
    "verify_cycles": 420,
    "verify_erase": 180,
    "verify_blocks": 45,
    "hard_gap": 2,
    "hard_subset": 45,
    "hard_duty": 16,
    "hard_random": 60,
    "hard_symmetric": 36,
    "hard_full": 1,
    "hard_grid": 1,
    "hard_seam": 4,
    "hard_chain": 3,
    "hard_veil": 52,
    "filters": 1100,
    "bulk": 400,
    "winds_order": 2800,
    "winds_simple": 1400,
    "winds_circles": 1400,
    "winds_blow": 1200,
    "digits_layers": 6,
    "digits_single": 4,
    "digits_flip3": 18,
    "digits_flip4": 6,
    "digits_shift": 4,
    "digits_cross": 16,
    "digits_optional": 8,
    "prices": 200,
    "residual": 3,
    "signed_projection": 360,
    "ring_boxes": 110,
    "joint": 160,
    "torus": 2,
    "agreement": 240,
    "shared": 160,
    "pricing": 1200,
    "local_sums": 144,
    "digits_translated": 12,
}


def main():
    import argparse
    import json

    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions active")
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--family", choices=tuple(RANGES))
    mode.add_argument("--full", action="store_true")
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--stop", type=int)
    args = p.parse_args()
    for family in RANGES if args.full else (args.family or "verify_general",):
        end = RANGES[family] if args.full or args.family else 10
        stop = args.stop if args.stop is not None else end
        if not 0 <= args.start <= stop:
            p.error("require 0 <= start <= stop")
        totals, examples = run(family, args.start, stop)
        print(
            json.dumps(
                dict(
                    family=family, start=args.start, stop=stop, counts=totals, examples=examples
                ),
                sort_keys=True,
            ),
            flush=True,
        )


if __name__ == "__main__":
    main()
