"""Check the robust half-target construction, with explicit odd subdivisions.

Run python3 -B verify_robust_chords.py. The smallest cases are also solved by
enumerating all core perfect matchings without any price or gate restriction.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random


def turns(perm):
    """Minimum cyclic changes over balanced unions of whole left chords."""
    m = len(perm)
    ans = 2*m
    for s in range((m+2)//3, 2*m//3+1):
        for subset in combinations(range(m), s):
            bit = [0]*(2*m)
            for i in subset:
                bit[i] = bit[m+perm[i]] = 1
            ans = min(ans, sum(x != bit[i-1] for i, x in enumerate(bit)))
    return ans


def instance(m, q, perm):
    k = 2*q*m
    length = k-4
    # Slot i has the red edge R_i--L_(i+1), followed by the blue edge
    # L_(i+1)--R_(i+1). Core ids are red slots, blue slots, then chords.
    edges = [(2*i, 2*i+1, 1) for i in range(k)]
    edges += [(2*i+1, (2*i+2) % (2*k), 0) for i in range(k)]
    for j in range(q):
        for t, h in enumerate(perm):
            u = j*m+t
            v = (j+q)*m+h
            edges.append((2*u+1, 2*v+1, 1))
            edges.append((2*v, 2*(j*m+(t+1) % m), 1))
    gates = {j*m for j in range(q)}
    expanded, on, off = [], [], []
    n = 2*k
    for e, (u, v, w) in enumerate(edges):
        path = [u]
        if e in gates:
            path.extend(range(n, n+2*length))
            n += 2*length
        path.append(v)
        start = len(expanded)
        expanded.extend((a, b, w ^ (i % 2))
                        for i, (a, b) in enumerate(zip(path, path[1:])))
        on.append(tuple(range(start, len(expanded), 2)))
        off.append(tuple(range(start+1, len(expanded), 2)))
    assert n == 2*(k+q*length)
    assert len({frozenset((u, v)) for u, v, _ in expanded}) == len(expanded)
    assert set(Counter(v for a, b, _ in expanded for v in (a, b)).values()) == {2, 3}
    return edges, expanded, on, off, n


def check(m, q, d, exhaustive=False):
    rng = Random(1000*m+q)
    perm = max((rng.sample(range(m), m) for _ in range(8)), key=turns)
    k = 2*q*m
    E, H, on, off, n = instance(m, q, perm)
    target = n//4
    V = frozenset(range(2*k))
    gates = {j*m for j in range(q)}
    stats = Counter()
    degree = {i: [] for i in V}
    for e, (a, b, _) in enumerate(E):
        degree[a].append((b, e))
        degree[b].append((a, e))
    assert all(len(N) == 3 for N in degree.values())

    def match(U, red_only):
        if not U:
            yield frozenset()
            return
        u = min(U)
        for v, e in degree[u]:
            if v in U and (not red_only or E[e][2]):
                for M in match(U-{u, v}, red_only):
                    yield M | {e}

    def full(M):
        F = tuple(i for e in range(len(E)) for i in (on[e] if e in M else off[e]))
        assert sorted(v for i in F for v in H[i][:2]) == list(range(n))
        stats["expanded"] += 1
        return sum(H[i][2] for i in F), F

    def group(v):
        return v//(2*m) % q

    cells = [frozenset(v for v in V if group(v) == j) for j in range(q)]
    all_cells = frozenset(range(q))

    @lru_cache(None)
    def local(j, holes):
        # Enumerate the actual red edges, including any gate subdivision.
        rows = list(match(cells[j]-holes, True))
        if not holes:
            assert len(rows) == 2
            assert {len(gates & M) for M in rows} == {0, 1}
            assert all(all(e < k for e in M) or all(e >= 2*k for e in M) for M in rows)
        else:
            assert len(rows) <= 1
        for M in rows:
            chosen = [i for e in M for i in on[e]]
            if j*m not in M:
                chosen.extend(off[j*m])
            inner = range(2*k+j*2*(k-4), 2*k+(j+1)*2*(k-4))
            assert sorted(v for i in chosen for v in H[i][:2]) == sorted((cells[j]-holes) | set(inner))
            assert sum(H[i][2] for i in chosen) == len(M)+(k-4)*len(gates & M)
            stats["local patterns"] += 1
        return tuple(rows)

    # Scan the two integer counters from the actual prices of the long paths.
    possible = {(t, b) for t in range(q+1) for b in range(k+1)
                if t <= k-b and k-b+t*(k-4) == target}
    assert possible == {((q-1)//2, 2)}
    t, _ = next(iter(possible))
    choices = [dict((len(M & gates), M) for M in local(j, frozenset())) for j in range(q)]
    seen, seen_on, seen_off = set(), set(), set()
    by_pairs = set()

    @lru_cache(None)
    def pins(g, need):
        # Each extra pin fixes at most one free bit. Scan every assignment to
        # up to 2d free groups, including both signs. Use actual local prices.
        base = [sum(H[i][2] for e in choices[j][0] for i in on[e]) for j in range(g)]
        top = [sum(H[i][2] for e in choices[j][1] for i in on[e]) for j in range(g)]
        assert set(b-a for a, b in zip(base, top)) == {k-4}
        goal = sum(base)+need*(k-4)
        for size in range(2*d+1):
            for chosen in combinations(range(g), size):
                for mask in range(1 << size):
                    fixed = {j: (mask >> i) & 1 for i, j in enumerate(chosen)}
                    low = sum(top[j] if fixed.get(j, 0) else base[j] for j in range(g))
                    high = sum(top[j] if fixed.get(j, 1) else base[j] for j in range(g))
                    assert low < goal < high and (goal-low) % (k-4) == 0
                    stats["pin patterns"] += 1

    for e, f in combinations(range(k, 2*k), 2):
        blue = frozenset((e, f))
        gone = frozenset(E[e][:2]+E[f][:2])
        hit = {group(v) for v in gone}
        rows = [local(j, gone & cells[j]) for j in hit]
        if not all(rows):
            continue
        fixed = blue.union(*(row[0] for row in rows))
        free = sorted(all_cells-hit)
        g, need = len(free), t-len(gates & fixed)
        if not 0 <= need <= g:
            continue
        if d is not None:
            assert min(need, g-need) > 2*d
            pins(g, need)
        stats["blue pairs"] += 1
        stats["targets"] += comb(g, need)
        # Store enough explicit witnesses to cover both states of each free
        # group and compare against all physical edge ids.
        if len(seen) < len(H):
            samples = [set(free[:need])]
            if 0 < need < g:
                samples.extend((samples[0]-{j}) | {free[need]} for j in free[:need])
                samples.extend((samples[0]-{free[0]}) | {j} for j in free[need:])
            for active in samples:
                M = fixed.union(*(choices[j][int(j in active)] for j in free))
                if not M <= seen_on or not gates-M <= seen_off:
                    value, ids = full(M)
                    assert value == target
                    seen.update(ids)
                    seen_on.update(M)
                    seen_off.update(gates-M)
        if exhaustive:
            for active in combinations(free, need):
                by_pairs.add(fixed.union(*(choices[j][int(j in active)] for j in free)))
    if exhaustive:
        all_targets = set()
        for M in match(V, False):
            w, ids = full(M)
            stats["brute PM"] += 1
            if w == target:
                all_targets.add(M)
        assert by_pairs == all_targets and len(by_pairs) == stats["targets"]
    assert seen == set(range(len(H)))
    assert 1000*turns(perm) >= 2*m
    print("m", m, "q", q, "d", d, "vertices", n, "covered edges", len(seen),
          "minimum turns", turns(perm), dict(stats))


if __name__ == "__main__":
    check(2, 5, None, True)
    check(2, 7, None, True)
    for d, m in ((1, 2), (1, 4), (1, 8), (2, 4)):
        check(m, 4*d+11, d)
