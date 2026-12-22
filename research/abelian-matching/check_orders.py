"""Layered cuts. Distinct anchors, real cofactor supports by enumeration.
No structural theorem, polynomial time LP, or large submodular oracle needed here.
"""

import itertools
import random
import sys
from collections import Counter, defaultdict

import networkx as nx

R = random.Random(1080)
C = Counter()


def instances(n, a):
    # union of several matchings, preserving some common blocks
    anchors = [list(range(n))]
    for _ in range(a - 1):
        p = R.choice(anchors)[:]
        z = R.sample(range(n), R.randrange(2, n + 1))
        for i, j in itertools.pairwise(z):
            p[i], p[j] = p[j], p[i]
        anchors.append(p)
    density = R.uniform(0, 0.29)
    E = {(i, P[i]) for P in anchors for i in range(n)}
    E.update((i, j) for i in range(n) for j in range(n) if R.random() < density)
    seq = []
    for P in anchors:
        Q = {j: i for i, j in enumerate(P)}
        T = set(R.sample(range(n), R.randrange(1, min(n, 4))))
        D = nx.DiGraph()
        D.add_nodes_from(set(range(n)) - T)
        D.add_edges_from((i, Q[j]) for i, j in E if i not in T and Q[j] not in T)
        blocks = [{i} for i in sorted(T)]
        comp = nx.condensation(D)
        blocks += [set(comp.nodes[t]["members"]) for t in nx.topological_sort(comp)]
        arr = {i: r for r, B in enumerate(blocks) for i in B}
        brr = {
            j: (len(blocks) + arr[Q[j]] if Q[j] in T else arr[Q[j]]) for j in range(n)
        }
        assert all(arr[i] <= brr[j] for i, j in E)
        seq.append((arr, brr, len(T)))
    q = R.randint(2, 8)
    w = {
        (i, j): 0 if all(l[i] == r[j] for l, r, _ in seq) else R.randrange(q)
        for i, j in E
    }
    return anchors, seq, w, q


def layout(anchors, seq, w):
    n = len(anchors[0])
    b = max(d for u, v, d in seq)
    a = len(seq)
    seen = []

    def spread(A, B, k, aux):
        assert len(A) == len(B) and set(aux) == A and set(aux.values()) == B
        if k == a:
            assert all(not h for (i, j), h in w.items() if i in A and j in B)
            seen.append((A, B, aux))
            return
        L, H, _ = seq[k]
        P = anchors[k]
        parts = defaultdict(dict)
        for i in A:
            if P[i] in B and L[i] == H[P[i]]:
                parts[L[i]][i] = P[i]
        left = A - {i for J in parts.values() for i in J}
        right = B - {j for J in parts.values() for j in J.values()}
        assert len(left) == len(right) <= b * (2 ** (k + 2) - 1)
        for i in sorted(left):
            seen.append(({i}, set(), {}))
        for _, J in sorted(parts.items()):
            spread(set(J), set(J.values()), k + 1, J)
        for j in sorted(right):
            seen.append((set(), {j}, {}))

    spread(set(range(n)), set(range(n)), 0, dict(enumerate(anchors[0])))
    L = {i: t for t, (A, B, _) in enumerate(seen) for i in A}
    H = {j: t for t, (A, B, _) in enumerate(seen) for j in B}
    assert len(L) == len(H) == n and all(L[i] <= H[j] for i, j in w)
    return seen


def partial(rows, cols, w, q):
    rows, cols = tuple(rows), set(cols)
    ans = defaultdict(set)

    def fill(i, free, holes, val):
        if not free:
            ans[tuple(sorted(holes + rows[i:]))].add(val % q)
            return
        if i == len(rows):
            return
        if len(rows) > len(free) + i:
            fill(i + 1, free, holes + (rows[i],), val)
        x = rows[i]
        for y in free:
            if (x, y) in w:
                fill(i + 1, free - {y}, holes, val + w[x, y])

    fill(0, cols, (), 0)
    return ans


def check(n, a):
    A, seq, w, q = instances(n, a)
    lay = layout(A, seq, w)
    C["instances"] += 1
    if len(set(map(tuple, A))) == a:
        C["distinct"] += 1
    Rset = set()
    Bset = set()
    WT = {(j, i): x for (i, j), x in w.items()}
    allv = partial(range(n), range(n), w, q)[()]
    for level, (rx, cy, sub) in enumerate(lay[:-1]):
        Rset |= rx
        Bset |= cy
        d = len(Rset) - len(Bset)
        if not d:
            continue
        C["gaps"] += 1
        C["max_d"] = max(C["max_d"], d)
        holes = partial(Rset, Bset, w, q)
        outs = partial(set(range(n)) - Bset, set(range(n)) - Rset, WT, q)
        cross = [(i, j) for i, j in w if i in Rset and j not in Bset]
        take = R.choice(A)
        M = {take[i]: i for i in Rset if take[i] in Bset}
        sources = Rset - set(M.values())
        assert len(M) == len(Bset) and len(sources) == d
        assert all(sum(take[x] == y for x, y in cross) == d for take in A)
        for free in R.sample(list(holes), min(3, len(holes))):
            P = set(free) - {R.choice(free)}
            support = {
                i: set() if i in P else holes.get(tuple(sorted(P | {i})), set())
                for i in Rset
            }
            actual = {(i, h) for i in Rset for h in support[i]}
            delta = 0
            edges = defaultdict(set)
            blocked = set()
            for j in Bset:
                i = M[j]
                v = w[i, j]
                J = set()
                for x in Rset:
                    if (x, j) not in w:
                        continue
                    for h in range(q):
                        edges[x, h].add((i, (h + w[x, j] - v) % q))
                    J.update((h + w[x, j]) % q for h in support[x])
                bad = {(i, (y - v) % q) for y in J if (y - v) % q not in support[i]}
                blocked |= bad
                delta += len(J)
            delta -= len(actual)
            assert len(blocked) == delta + sum(len(support[i]) for i in sources)
            C["signals"] += 1
            if blocked:
                C["signals_bad"] += 1
            C["max_bad"] = max(C["max_bad"], len(blocked))
            reachable = {(i, h) for i in sources for h in support[i]}
            todo = list(reachable)
            while todo:
                for p in edges[todo.pop()] - reachable - blocked:
                    todo.append(p)
                    reachable.add(p)
            assert actual == reachable
            if len(blocked) > d * q:
                C["above_dq"] += 1
        # verify joining and costs including terminal edges in their own positions
        if len(cross) < 15 and d <= 4:
            yes = set()
            for batch in itertools.combinations(cross, d):
                left = tuple(sorted(x for x, y in batch))
                right = tuple(sorted(y for x, y in batch))
                if left in holes and right in outs:
                    z = sum(w[e] for e in batch)
                    yes.update(
                        (u + v + z) % q for u in holes[left] for v in outs[right]
                    )
            assert yes == allv
            C["joins"] += 1


if __name__ == "__main__":
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 150):
        check(R.randrange(4, 10), R.randrange(1, 5))
    print(sorted(C.items()))
