"""Check exact defect, connectivity, allowed edges and both directions of padding."""
from collections import Counter

import networkx as nx

from degree_kernel import reduce
from linear_padding import pad
from robust_search import degree_sum, underlying
from verify_padding import example, reference


def audit(n, edges, left, m=3):
    old, _, _ = reference(n, edges)
    if not old:
        return Counter(no_base=1)
    P = pad(n, edges, m=m, left=left)
    G = underlying(P.n, P.edges)
    assert G.number_of_edges() == len(P.edges)
    scale = P.n if left is None else P.n//2
    old_scale = n if left is None else n//2
    assert scale == 3*old_scale+2*m
    assert min(dict(G.degree()).values()) == m
    assert scale-degree_sum(G, P.left) == 3*old_scale
    if left is not None:
        assert len(P.left) == scale
        assert all((u in P.left) != (v in P.left) for u, v, _ in P.edges)
    assert nx.node_connectivity(G) == m
    table, mask, states = reference(P.n, P.edges, P.gate)
    assert mask == (1 << len(P.edges))-1
    assert all(cost % 2 == g for cost, g in table)
    assert {c for c, g in table if not g} == {2*c for c, _ in old}
    for (cost, g), M in table.items():
        if not g:
            assert sum(edges[i][2] for i in P.recover(M))*2 == cost
    for (cost, _), M in old.items():
        back = P.recover(P.lift(M))
        assert sum(edges[i][2] for i in back) == cost
    return Counter(embedded=1, covered=len(P.edges), states=states, even=len(old),
                   odd=len(table)-len(old))


def run(family, start, stop):
    records = Counter()
    for i in range(start, stop):
        n, edges, _, left = example(family, i)
        records.update(audit(n, edges, left))
        records["cases"] += 1
    return dict(records), {}


def roundtrip():
    """The square has costs zero and two. Padding leaves a hole at two."""
    n, edges, _, left = example("bipartite", 105)
    P = pad(n, edges, m=64, left=left)
    K = reduce(P.n, P.edges)
    assert K.solved is None and K.info["defect"] == 6 and K.n < 50
    table, _, _ = reference(K.n, K.edges)
    counts = set()
    for (x, _), M in table.items():
        for k in range(K.L+1):
            t = x + K.alpha + 2*k
            counts.add(t)
            restored = K.lift(M, 2*k)
            if t % 2 == 0:
                assert sum(edges[i][2] for i in P.recover(restored)) == t//2
    assert counts == {0, 1, 3, 4, 5, 7}
    return P.n, K.n, sorted(counts)


def checks():
    for left in (None, set()):
        audit(0, [], left)
    for left in (None, {0, 2}):
        audit(4, [(0, 1, 1), (0, 1, 0), (1, 0, 1), (2, 3, 1), (1, 2, 1)], left)
    return True


FAMILIES = {"general": 729, "bipartite": 256, "random": 200, "board": 200}

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print("boundary cases", checks())
    print("round trip", roundtrip())
    for name, n in FAMILIES.items():
        print(name, run(name, 0 if args.full else n-1, n)[0])
