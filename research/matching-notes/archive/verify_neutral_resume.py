"""Small independent checks for §112.2–3. Uses singleton boxes from exact
enumeration, not the construction of bounded families of boxes.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
if __package__:
    from .verify_neutral_arm import graph, subsets
else:
    from verify_neutral_arm import graph, subsets


def support(nodes, edges):
    adj = {i: [] for i in nodes}
    for i, j, w in edges:
        adj[i].append((j, w))
        adj[j].append((i, w))

    @lru_cache(None)
    def fees(S):
        if not S:
            return {0}
        i = min(S)
        return {w + z for j, w in adj[i] if j in S for z in fees(S - {i, j})}
    return fees(frozenset(nodes))


def check_shrink(G, K, Y, owner, ordinary, active, V, rows, E0, W, PM, stats):
    # Fix the exterior solution and the nonordinary arm contacts, then check
    # all newly available completions on the smaller graph against G.
    core = V - E0
    def shell(u):
        return u not in core
    def nonordinary(u, v):
        return shell(u) and not shell(v) and owner[v] in active and (u, v) not in ordinary
    def fee(e):
        return W[tuple(sorted(e))]
    outside = {u for e in PM if sum(shell(a) for a in e) == 1 for u in e if shell(u)}
    if len(outside) not in (len(rows), len(rows) - 2):
        return
    taken = {p: [] for p in active}
    used = set()
    ports = {p: set() for p in active}
    fixed = 0
    for i, j in PM:
        if shell(i) and shell(j):
            fixed += fee((i, j))
            continue
        if not shell(i) and not shell(j) and owner[i] == owner[j]:
            fixed += fee((i, j))
            continue
        for x, u in ((i, j), (j, i)):
            if shell(u) or owner[u] not in active:
                continue
            p = owner[u]
            if nonordinary(x, u):
                taken[p].append((x, u))
                fixed += fee((x, u))
                used.add(x)
            else:
                assert u in Y[p]
                ports[p].add(u)
    if any(len(taken[p])+1-len(ports[p]) not in (0, 2) for p in active):
        return
    stats["eligible matchings"] += 1
    n = len(K)
    L = set(range(n))
    rem = outside - used
    slot = {}
    add = {}
    delta = {}
    forced = []
    reserved = {}
    for p in L:
        def price(v):
            S = K[p] - {v}
            return 0 if not S else W[tuple(sorted(S))]
        a = price(min(Y[p]))
        for v in Y[p]:
            delta[v] = price(v) - a
        if p not in active or not taken[p]:
            for v in Y[p]:
                slot[v] = p
            fixed += a
            if p in active:
                fixed -= sum(price(v) for v in ports[p])
            continue
        for j, v in enumerate(sorted(ports[p])):
            slot[v] = p if j == 0 else n + v
            if j == 0:
                reserved[p] = v
            else:
                add[slot[v]] = v
            fixed -= delta[v]
        if not ports[p]:
            forced.append((p, 3*n + 58 + p, 0))
    # Source labels of remaining rows are kept separate from the slot IDs.
    row_id = {v: 9*n + 90 + v for v in rem}
    nonbase = set(row_id.values()) | {z for _, z, _ in forced} | set(add)
    assert len(nonbase) <= len(outside)
    base_edges = []
    extras = forced[:]
    for i, j in W:
        if shell(i) and shell(j):
            continue
        if not shell(i) and not shell(j):
            if owner[i] == owner[j]:
                continue
            c = fee((i, j)) + delta[i] + delta[j]
            x, y = owner[i], owner[j]
            base_edges.append((x, y, c, i, j))
            if i in slot and j in slot and (slot[i] not in L or slot[j] not in L):
                extras.append((slot[i], slot[j], c))
        else:
            u, v = (i, j) if shell(i) else (j, i)
            if u in rem and not nonordinary(u, v) and v in slot:
                extras.append((row_id[u], slot[v], fee((u, v)) + delta[v]))
    bad = lambda e, p: ((e[0] == p and e[3] != reserved[p]) or
                        (e[1] == p and e[4] != reserved[p]))
    flags = []
    for p in reserved:
        kept = [e for e in base_edges if not bad(e, p)]
        if support(L, [e[:3] for e in kept]):
            base_edges = kept
        else:
            flags.append(p)
    m = len(flags)+1
    coded = [(e[0], e[1], m*e[2] + sum(bad(e, p) for p in flags))
             for e in base_edges]
    assert len(support(L, coded)) == 1
    coded += [(x, y, m*c) for x, y, c in extras]
    values = support(L | nonbase, coded)
    decoded = {fixed + c//m for c in values if c % m == 0}
    assert sum(map(fee, PM)) in decoded
    assert decoded <= G, (decoded, G, PM)
    stats["decoded fees"] += len(decoded)
    stats["flagged"] += bool(flags)
    stats["multiple flags"] += len(flags) >= 2
    stats["filtered fees"] += sum(c % m != 0 for c in values)
    stats["strict shrink"] += len(nonbase) < len(outside)


def cuts(K, V, rows, E0, W, PMs, stats):
    _, nbr, maximum, pms = graph(len(V)+len(rows), W)
    def d(S, Y):
        return max((len(T) for T in subsets(Y) if pms(S-T)), default=-1)
    def crossing(PM, D, B):
        return sum(1 for i, j in PM if (i in D and j in B) or (i in B and j in D))
    for I in subsets(range(len(K))):
        if len(I) % 2 != 1:
            continue
        D = frozenset().union(*(K[i] for i in I))
        T = V - D
        Y = nbr(D) & T
        if d(T, Y) != 1:
            continue
        allowed = {y for y in Y if pms(T - {y})}
        if not all(pms(D-{v}) for y in allowed for v in nbr({y}) & D):
            continue
        B = T - Y
        F = frozenset(v for v in B if maximum(B-{v}) == maximum(B))
        parts = []
        rest = F
        while rest:
            f = frozenset([min(rest)])
            while nbr(f) & rest:
                f |= nbr(f) & rest
            parts.append(f)
            rest -= f
        N = [nbr(f) & T for f in parts]
        U = frozenset().union(*N) | Y
        assert len(U) == len(parts)+1
        tight = set()
        for J in subsets(range(len(parts))):
            if len(set().union(*(N[j] for j in J))) == len(J):
                tight.update(J)
        shell = frozenset().union(*(parts[j] | N[j] for j in tight))
        arm = T - shell
        assert d(shell, shell & nbr(V - shell)) == 0
        assert allowed == Y - shell
        assert d(arm, frozenset(allowed)) == 1
        assert all(pms(arm-{y}) for y in allowed)
        assert not (allowed & E0)
        stats["odd shores"] += 1
        for pm in PMs:
            t = crossing(pm, D, T | rows)
            if t not in (len(rows)+1, len(rows)-1):
                continue
            h = crossing(pm, shell | rows, arm | D)
            r = crossing(pm, arm, shell | rows)
            s = crossing(pm, arm, D)
            assert len(rows)+1-t == len(rows)-h + r+1-s
            assert h in (len(rows), len(rows)-2) and r+1-s in (0, 2)
            stats["high odd transfers"] += 1
            stats["nonempty new shell"] += bool(shell)


def trial(rng, stats):
    n = rng.choice((4, 6))
    active = set(rng.sample(range(n), rng.randint(1, min(3, n))))
    K, Y, owner = [], [], {}
    W = {}
    ident = 0
    for p in range(n):
        block = frozenset(range(ident, ident + (3 if p in active else 1)))
        ident += len(block)
        K.append(block)
        owner.update((x, p) for x in block)
        Y.append(block - {max(block)} if p in active else block)
        if p in active:
            a, b, f = sorted(block)
            W[a, f], W[b, f] = rng.randint(-6, 6), rng.randint(-6, 6)
            if rng.randrange(2):
                W[a, b] = rng.randint(-9, 9)
    shift = {u: 0 for y in Y for u in y}
    for p in active:
        a, b, f = sorted(K[p])
        shift[b] = W[a, f] - W[b, f]
    potentials = [rng.randrange(-10, 11) for _ in range(n)]
    for p, q in combinations(range(n), 2):
        for i in Y[p]:
            for j in Y[q]:
                if (p % 2 == 0 and q == p+1 and i == min(Y[p]) and j == min(Y[q])) or rng.random() < .21:
                    W[i, j] = potentials[p]+potentials[q] - shift[i] - shift[j]
    E0 = frozenset((ident, ident+1))
    W[ident, ident+1] = rng.randrange(-11, 12)
    V = frozenset(range(ident+2))
    rows = frozenset(range(ident+2, ident+2+rng.choice((2, 4))))
    ordinary = set()
    for i in range(ident):
        if rng.random() < .33:
            W[i, ident] = rng.randrange(-12, 13)
            if i in Y[owner[i]] and rng.randrange(2):
                ordinary.add((ident, i))
        for j in rows:
            if rng.random() < .28:
                W[i, j] = rng.randrange(-13, 14)
    for j in rows:
        if rng.random() < .8:
            W[ident+1, j] = rng.randrange(-8, 9)
    _, _, _, pms = graph(len(V)+len(rows), W)
    assert len(support(V, [(i, j, w) for (i, j), w in W.items() if j in V])) == 1
    allpm = pms(V | rows)
    G = {sum(W[e] for e in m) for m in allpm}
    stats["graphs"] += 1
    stats["matchings"] += len(allpm)
    sample = rng.sample(allpm, min(24, len(allpm)))
    for PM in sample:
        check_shrink(G, K, Y, owner, ordinary, active, V, rows, E0, W, PM, stats)
    cuts(K, V, rows, E0, W, sample, stats)


def double_flag(stats):
    # Both chosen proxies can only use edge 0–3, which lies on no base PM.
    # With the two additional slots, 1–6 and 4–7 cover the remaining vertices.
    K = [frozenset(a) for a in ((0, 1, 2), (3, 4, 5), (6,), (7,))]
    Y = [K[0]-{2}, K[1]-{5}, K[2], K[3]]
    owner = {i: p for p, arm in enumerate(K) for i in arm}
    V = frozenset(range(8))
    rows = frozenset((8, 9))
    W = {(0, 2): 1, (1, 2): 5, (3, 5): -4, (4, 5): 3,
         (0, 3): -7, (1, 6): 3, (4, 7): 1, (2, 8): 2, (5, 9): -9}
    _, _, _, pms = graph(10, W)
    sol, = pms(V | rows)
    stats["graphs"] += 1
    stats["matchings"] += 1
    check_shrink({sum(W[e] for e in sol)}, K, Y, owner, set(), {0, 1},
                 V, rows, frozenset(), W, sol, stats)
    assert stats["multiple flags"] == 1


def main():
    rng = Random(639008)
    stats = Counter()
    double_flag(stats)
    for _ in range(1500):
        trial(rng, stats)
    print(dict(stats))


if __name__ == "__main__":
    main()
