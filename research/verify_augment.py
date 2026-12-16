"""Finite checks of the long-augmentation argument on explicit unweighted graphs.

The decision algorithm does not call this program. The path enumerator
can take exponential time. Graphs here have two fixed exposed roots.
"""
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import Random

import networkx as nx


def given(half, extra=()):
    """An alternating path of length half with optional additional edges."""
    n = 2*half
    H = nx.path_graph(n)
    H.add_edges_from(extra)
    mate = {u: (u+1 if u % 2 else u-1) for u in range(1, n-1)}
    return H, mate


def routes(H, mate):
    """Enumerate simple alternating paths. Stop at the other root."""
    roots = set(H)-mate.keys()
    assert len(roots) == 2
    inf = len(H)+1
    best = inf
    d = dict.fromkeys(H, inf)
    for root in sorted(roots):
        d[root] = 0
        todo = deque([(root, 1 << root, 0)])
        seen = set()
        while todo:
            u, mask, cost = todo.popleft()
            if (u, mask) in seen:
                continue
            seen.add((u, mask))
            for v in H[u]:
                if mask >> v & 1:
                    continue
                if v in roots:
                    best = min(best, cost+1)
                else:
                    w = mate[v]
                    assert not (mask >> w & 1)
                    d[w] = min(d[w], cost+1)
                    todo.append((w, mask | (1 << v) | (1 << w), cost+1))
    return best, d


def costs(H, mate):
    """Minimum costs by direct pairing on the residual vertex subset."""
    inf = len(H)+1
    roots = set(H)-mate.keys()
    V = frozenset(H)

    @lru_cache(None)
    def optimum(A):
        if not A:
            return 0
        u = min(A)
        best = inf
        for v in H[u]:
            if v in A:
                best = min(best, int(mate.get(u) != v) + optimum(A-{u,v}))
        return best

    distance = {v: min(optimum(V-{x,v}) for x in roots if x != v) for v in H}
    return optimum(V), distance, optimum


def thick_layer(H, mate, d, t, a, prior=frozenset()):
    """Measure internal deficiency and form the resulting Tutte partition."""
    S = {x for x in H if d[x] <= t}
    later = {x for x in H if t < d[x] <= t+a+2 and d[x] <= len(H)}
    B = later | {mate[v] for v in later}
    D = S-B
    A = {mate[u] for u in D if u in mate}-D
    F = set(H) - (A | D | B)
    assert all(v not in F for u in D for v in H[u])
    K = H.subgraph(D)
    M = nx.max_weight_matching(K, maxcardinality=True)
    initial = (len(D)-len(A)-2)//2
    assert initial*2 == sum(1 for u in D if mate.get(u) in D)
    gap = len(M)-initial
    assert gap >= 0 and 2*a*gap <= len(D)
    if a > 2:
        assert (a-2)*gap <= len(H)-len(prior)

    if a == 3:  # The width-five windows used by the harmonic argument.
        harmonic = sum((Fraction(2, 1 + t - d[x]) for x in S if x not in prior), Fraction())
        assert gap <= harmonic

    # One maximizer in Tutte–Berge, via exposed vertices in maximum matchings.
    if gap == 0 and not K.number_of_edges():
        free = D
    else:
        free = {v for v in D if len(nx.max_weight_matching(
            K.subgraph(D-{v}), maxcardinality=True)) == len(M)}
    U = {v for u in free for v in K[u]} - free
    parts = list(nx.connected_components(K.subgraph(D-U)))
    X = U | A | B
    odd = sum(len(C) % 2 for C in parts)
    assert len(X)-odd == len(B)+2*gap-2
    assert len(X) >= odd
    assert len(X) + len(F) + sum(map(len, parts)) == len(H)
    assert all(w in C or w in X for C in parts for v in C for w in H[v])
    return gap, X, F, parts


def audit(H, mate, *, check_layers=False, check_prior=False):
    """Check component completion and all eligible new edges separately."""
    score = Counter()
    r, d = routes(H, mate)
    best, df, optimum = costs(H, mate)
    assert (r,d) == (best,df)
    assert r <= len(H)//2
    score["instances"] += 1
    for t in range((r-2)//2+1):
        S = {v for v in H if d[v] <= t}
        for C in nx.connected_components(H.subgraph(S)):
            added = [(x,y) for x,y in combinations(sorted(C), 2) if not H.has_edge(x, y)]
            if not added:
                continue
            score["cliques"] += 1
            score["edges"] += len(added)
            for x, y in added:
                assert optimum(frozenset(H)-{x,y}) >= r-1-2*t
            G = H.copy()
            G.add_edges_from(added)
            post, d2, smaller = costs(G, mate)
            assert post >= r-2*t
            if post < r:
                score["shorter"] += 1
                if post == r-2*t:
                    score["sharp"] += 1
            if check_prior:
                for a in [3,4]:
                    for s in range(post):
                        if post <= a:
                            continue
                        thick_layer(G, mate, d2, s, a, C)
                        score["after_fill"] += 1
            smaller.cache_clear()
    if check_layers:
        for a in range(1, min(5, r)):
            for t in range(r+1):
                k, *_ = thick_layer(H, mate, d, t, a)
                score["layers"] += 1
                score["positive_gap"] += int(k > 0)
    optimum.cache_clear()
    return score


def make(name, i):
    kind, m = name.split("_")
    b = int(m)
    rng = Random(690123+i)
    n = 2*b
    if kind == "all":
        # Given the fixed reference matching, enumerate all choices outside it.
        mate = {u: (u+1 if u % 2 else u-1) for u in range(1, n-1)}
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(mate.items())
        for u, v in combinations(range(n), 2):
            if mate.get(u) != v:
                if i % 2:
                    G.add_edge(u, v)
                i //= 2
        return G, mate
    if kind == "path":
        H, mate = given(b)
        k = rng.randrange(1,b+2)
        possible = [(u, v) for u, v in combinations(range(2*b), 2) if v > u+1]
        H.add_edges_from(rng.sample(possible, k))
        return H, mate
    if kind == "cloud":
        # A tail of matched pairs not needed by the given augmenting path.
        H, mate = given(b-2)
        mate.update({u: (u ^ 1) for u in range(n-4,n)})
        H.add_edges_from(mate.items())
        possible = [(u, v) for u, v in combinations(range(2*b), 2) if not H.has_edge(u,v)]
        H.add_edges_from(rng.sample(possible, rng.randrange(3, b+6)))
        return H, mate
    raise ValueError(kind)


def run(family, start, stop):
    cnt = Counter()
    ex = {}
    for i in range(start, stop):
        H, mate = make(family, i)
        cnt["cases"] += 1
        if family.startswith("all") and costs(H, mate)[0] > len(H)//2:
            continue
        c = audit(H, mate, check_layers=(i%10==0), check_prior=(i%25==0))
        cnt.update(c)
        for name in ("sharp", "shorter", "positive_gap"):
            if c[name]:
                ex.setdefault(name, [i])
    return dict(cnt), ex


def example():
    H, N = given(7, [(0, 6), (0, 2), (2, 5)])
    before, d = routes(H, N)
    S = {x for x in H if d[x] <= 1}
    C = nx.node_connected_component(H.subgraph(S), 0)
    assert C == {0, 1, 2, 5} and before == 6
    G = H.copy()
    G.add_edges_from(combinations(sorted(C), 2))
    after, _ = routes(G, N)
    assert after == 5
    return audit(H, N, check_layers=True, check_prior=True)


CHECKS = (
    ("all_3", 8192), ("path_6", 3200), ("path_8", 3600),
    ("path_10", 2400), ("cloud_8", 3200), ("cloud_10", 2000),
)

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print("clique example", example())
    for kind, size in CHECKS:
        print(kind, run(kind, 0, size if args.full else 12))
