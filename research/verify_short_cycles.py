"""Construct the existential certificate using a supplied lexicographic witness.

The decision algorithm in short_cycles.py never calls this test harness.
This file uses enumeration to choose witnesses and to check the short-cycle
claims at deliberately small, adjustable thresholds.
"""
from collections import Counter
from itertools import product
from random import Random
import networkx as nx

from short_cycles import all_totals, decode, parameters, verify, weight


def enumerate_totals(n, E):
    """First lexicographic representative using the input edge IDs in row order."""
    choices = [[] for j in range(n)]
    for i, (u, v, _) in enumerate(E):
        choices[u].append((i, 1 << v))
    first = {}

    def visit(row, cols, ids, total):
        if row == n:
            first.setdefault(total, tuple(ids))
        else:
            for i, mask in choices[row]:
                if not cols & mask:
                    ids.append(i)
                    visit(row + 1, cols | mask, ids, total + E[i][2])
                    ids.pop()

    visit(0, 0, [], 0)
    return first


def arcs(n, E, M):
    owner = {E[i][1]: u for u, i in enumerate(M)}
    out = [[] for _ in range(n)]
    for i, (u, v, c) in enumerate(E):
        if M[u] != i:
            out[u].append((owner[v], c - E[M[u]][2], i))
    return out


def one_short(A, allowed, bound, accept):
    """Enumerate simple directed cycles with their least vertex first."""
    def extend(u, gain, initial):
        for v, cost, i in A[u]:
            first = i if initial is None else initial
            if v == root:
                if accept(root, first, gain + cost):
                    return tuple(path), gain + cost
            elif v > root and v in allowed and v not in path and len(path) < bound:
                path.append(v)
                found = extend(v, gain + cost, first)
                path.pop()
                if found:
                    return found
        return None

    for root in sorted(allowed):
        path = [root]
        found = extend(root, 0, None)
        if found:
            return found
    return None


def split_gains(A, M, p, q, stats):
    live = set(range(len(M)))
    freq = Counter()
    cut = len(M)
    sign = 1
    while True:
        C = one_short(A, live, p, lambda r, i, d: i < M[r])
        if C is None:
            break
        path, gain = C
        assert gain
        s = 1 if gain > 0 else -1
        freq[s] += 1
        live.difference_update(path)
        stats["early_cycles"] += 1
        if freq[s] == q:
            sign = s
            cut = path[0] + 1
            stats["thresholds"] += 1
            break
    hits = 0
    while True:
        C = one_short(A, {j for j in live if j >= cut}, q,
                      lambda r, i, d: sign*d < 0)
        if C is None:
            break
        hits += 1
        assert hits < p
        live.difference_update(C[0])
        stats["late_cycles"] += 1
    assert not one_short(A, live, p, lambda r, i, d: r < cut and i < M[r])
    assert len(M) - len(live) <= (2*q-1)*p + (p-1)*q
    return live, cut, sign


def reduce_diameter(G, radius, stats):
    removed = set()
    work = list(nx.strongly_connected_components(G))
    while work:
        side = work.pop()
        if len(side) == 1:
            continue
        H = G.subgraph(side)
        bad = None
        for u in sorted(side):
            dist = nx.single_source_shortest_path_length(H, u, cutoff=2*radius)
            if len(dist) < len(side):
                bad = u, min(side - set(dist))
                break
        if bad is None:
            continue
        u, v = bad
        left = nx.single_source_shortest_path_length(H, u, cutoff=radius)
        right = nx.single_source_shortest_path_length(H.reverse(copy=False), v, cutoff=radius)
        assert not (left.keys() & right.keys())
        ball = min([left, right], key=len)
        inner = {x for x, j in ball.items() if j == 0}
        layers = []
        for r in range(1, radius+1):
            S = {x for x, j in ball.items() if j == r}
            layers.append((len(S) / len(inner), r, S, set(inner)))
            inner.update(S)
        _, j, layer, charged = min(layers)
        a = radius // (2*len(G)-1).bit_length()
        assert layer and (not a or a * len(layer) <= len(charged))
        assert 2*len(charged) <= len(side)
        removed.update(layer)
        stats["layer_pins"] += len(layer)
        children = list(nx.strongly_connected_components(G.subgraph(side - layer)))
        assert all(not (X & charged) or X <= charged for X in children)
        work.extend(children)
    G.remove_nodes_from(removed)
    return removed


def cheapest(E, M, live, sign):
    from span_flow import assignment
    R = {r: j for j, r in enumerate(sorted(live))}
    C = {E[M[r]][1]: j for r, j in R.items()}
    edges = [(R[u], C[v], c) for u, v, c in E if u in R and v in C]
    result = assignment(len(live), edges, sign)
    loose = []
    for r in sorted(live):
        _, v, c = E[M[r]]
        if sign*c > result.rows[R[r]] + result.cols[C[v]]:
            loose.append(r)
    return result.value, loose


def certify(n, E, M, p, q, radius, stats):
    D = 2*radius
    assert radius >= 1 and p > D and q > D
    A = arcs(n, E, M)
    live, cut, sign = split_gains(A, M, p, q, stats)
    pins = set(range(n)) - live

    G = nx.DiGraph()
    G.add_nodes_from(sorted(live))
    G.add_edges_from((u, v) for u in live for v, _, _ in A[u] if v in live)
    for row in range(cut+1):
        if row != cut and row not in G:
            continue
        pins.update(reduce_diameter(G, radius, stats))
        if row == cut:
            break
        if row in G:
            for v, _, i in A[row]:
                if v in G and i < M[row]:
                    assert not nx.has_path(G, v, row)
            G.remove_node(row)

    # Check the distance-to-optimum inequality against an assignment dual.
    suffix = set(G)
    assert suffix == {r for r in range(cut, n) if r not in pins}
    opt, loose = cheapest(E, M, suffix, sign)
    gap = sign * weight(E, (M[r] for r in suffix)) - opt
    assert 0 <= gap and gap*(q-D) <= 2*len(suffix)*D
    stats["gap"] += gap
    while loose:
        r = loose[0]
        pins.add(r)
        suffix.remove(r)
        old = opt
        opt, loose = cheapest(E, M, suffix, sign)
        assert opt + sign*E[M[r]][2] > old
        stats["extra_pins"] += 1
    assert sign * weight(E, (M[r] for r in suffix)) == opt
    answer = decode(n, E, sorted(M[r] for r in pins), cut, sign)
    assert verify(n, E, answer) == weight(E, M)
    chosen = {E[i][0]: i for i in answer}
    assert all(chosen[r] == M[r] for r in range(cut))
    stats["decoded"] += 1
    return pins, cut, sign, answer


def instance(family, i):
    if family == "ternary":
        n = 3
        data = []
        for u, v in product(range(n), repeat=2):
            if i % 3:
                data.append((u, v, i % 3 - 1))
            i //= 3
        return n, data
    if family == "small_parallel":
        n = 2
        E = []
        for u, v in product(range(n), repeat=2):
            E.extend((u, v, c) for c in (0, 1) if i & (1 << c))
            i >>= 2
        return n, E
    rng = Random(5532907+i)
    k = int(family.split("_")[1])
    if family.startswith("mix_"):
        E = [(j, j, rng.randrange(2)) for j in range(k)]
        d = rng.randint(10, 60)
        E += [(u, v, rng.randrange(2)) for u, v in product(range(k), repeat=2)
              if rng.randrange(100) < d]
    elif family.startswith("rings_"):
        E = []
        pos = 0
        while pos < k:
            size = min(k - pos, rng.randint(2, 6))
            gain = rng.choice([0, 1])
            E.extend((pos+j, pos+j, gain) for j in range(size))
            E.extend((pos+j, pos+(j+1) % size, 1-gain) for j in range(size))
            pos += size
    else:
        raise ValueError(family)
    rng.shuffle(E)
    return k, E


def example():
    """Exercise both selections and a nonzero post-separation gap."""
    E = []
    for j in (0, 3, 6):
        E.extend((j+i, j+(i+1) % 3, 1) for i in range(3))
        E.extend((j+i, j+i, 0) for i in range(3))
    E.extend([(9, 9, 1), (10, 10, 0), (9, 10, 0), (10, 9, 0)])
    E.extend((11+i, 11+i, int(i == 0)) for i in range(4))
    E.extend((11+i, 11+j, int(j != (i+1) % 4))
             for i in range(4) for j in range(4) if i != j)
    M = enumerate_totals(15, E)[2]
    assert all(E[a][0] == E[a][1] for a in M)
    counts = Counter()
    pins, cut, sign, recovered = certify(15, E, M, 3, 3, 1, counts)
    assert counts["late_cycles"] == 1 and counts["thresholds"] == 1
    assert counts["gap"] == 1 and counts["extra_pins"] == 1
    assert len(pins) == 12 and cut == 7 and sign == 1
    return counts


def run(family, start, stop):
    counts = Counter()
    for i in range(start, stop):
        n, E = instance(family, i)
        ref = enumerate_totals(n, E)
        counts["cases"] += 1
        counts["totals"] += len(ref)
        if n <= 4:
            tested = all_totals(n, E)
            assert tested.keys() == ref.keys()
            for t, x in tested.items():
                assert verify(n, E, x) == t
        p = parameters(n)
        for t, M in ref.items():
            assert verify(n, E, M) == t
            pins, *_ = certify(n, E, M, p.prefix, p.suffix, p.radius, counts)
            assert len(pins) <= p.budget
            if n > 3:
                certify(n, E, M, 3, 3 + i % 2, 1, counts)
    return dict(counts), {}


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    settings = parser.parse_args()
    nums = [("small_parallel", 256), ("ternary", 3**9), ("mix_6", 1400),
            ("mix_7", 800), ("mix_8", 400), ("rings_16", 280)]
    print("targeted example", dict(example()))
    for name, N in nums:
        first = 0 if settings.full else N-6
        print(name, run(name, first, N)[0])
