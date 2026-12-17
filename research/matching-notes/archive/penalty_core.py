"""Structural kernel of Sections 100.1-100.3 (NetworkX 3.2.1).

Every vertex set uses the original 0-based IDs. A triple (O, groups, Z)
consists of ordinary vertices, odd factor-critical groups, and the even
blue remainder. For ordinary blocks |O| = len(groups) + 1, while the
merged balanced triple has |O| = len(groups).
"""
import networkx as nx


def _optimum(vertices, scores, cardinality=False):
    """Maximum weight without a cardinality requirement unless requested."""
    G = nx.Graph()
    G.add_nodes_from(sorted(vertices))
    G.add_weighted_edges_from((u, v, w) for (u, v), w in scores.items()
                              if w > 0 and u in vertices and v in vertices)
    M = nx.max_weight_matching(G, maxcardinality=cardinality)
    return tuple((min(u, v), max(u, v)) for u, v in M)


def _prices(vertices, costs):
    """On a zero-penalty core, make every vertex avoidable at the optimum."""
    y = dict.fromkeys(vertices, -1)
    scores = {e: 2 + c for e, c in costs.items()}
    incident = {v: [] for v in vertices}
    for e in scores:
        for v in e:
            incident[v].append(e)
    value = len(vertices)
    for v in sorted(vertices):
        if not value:
            break
        # The best value avoiding v stays constant during the consecutive
        # unit decrements at v. All old optima survive, so previously
        # avoidable vertices never have to be tested again.
        M = _optimum(vertices - {v}, scores)
        drop = value - sum(scores[e] for e in M)
        assert 0 <= drop <= 2
        y[v] += drop
        value -= drop
        for e in incident[v]:
            scores[e] -= drop
    assert all(w <= 2 for w in scores.values())
    return y, scores


def _components(vertices, scores, layer):
    G = nx.Graph()
    G.add_nodes_from(sorted(vertices))  # isolated vertices are components
    G.add_edges_from(e for e, w in scores.items() if w >= layer)
    return tuple(frozenset(C) for C in nx.connected_components(G))


def decompose(n, edges):
    """Return None if there is no PM, else the dictionary of Section 100.

    edges consists of undirected (u, v, 0 or 1) triples. Loops are ignored.
    Parallel endpoints need only the larger color for the maximizations.
    Keep all original edges for any downstream exact-matching algorithm.
    K maximizes red count minus number of unmatched vertices.
    """
    if not isinstance(n, int) or n < 0:
        raise ValueError("expected a nonnegative vertex count")
    colors = {}
    for u, v, c in edges:
        if not (isinstance(u, int) and isinstance(v, int) and
                0 <= u < n and 0 <= v < n and c in (0, 1)):
            raise ValueError("expected 0/1 edges with vertex IDs in 0..n-1")
        if u != v:
            e = min(u, v), max(u, v)
            colors[e] = max(colors.get(e, 0), int(c))
    if n % 2:
        return None
    V = frozenset(range(n))
    # Among all maximum-penalty-score matchings, maximize edge count.
    score = {e: (2 + colors[e]) * (n + 1) + 1 for e in sorted(colors)}
    M = _optimum(V, score)
    if 2 * len(M) < n and 2 * len(_optimum(V, score, cardinality=True)) < n:
        return None
    K = sum(2 + colors[e] for e in M) - n
    core = frozenset(v for e in M if not colors[e] for v in e)
    U = V - core
    assert 0 <= len(U) <= 8 * K
    costs = {e: colors[e] for e in score if e[0] in core and e[1] in core}
    y, residual = _prices(core, costs)
    first = _components(core, residual, 1)
    second = _components(core, residual, 2)
    parent = {v: i for i, C in enumerate(first) for v in C}
    odd = [[] for C in first]
    for B in second:
        if all(y[v] == -1 for v in B):
            odd[parent[min(B)]].append(B)

    high = frozenset(v for v in core if y[v] == 1)
    pure, blocks = [], []
    balanced_O, balanced_groups, balanced_Z = set(), [], set()
    for C, groups in zip(first, odd):
        O = frozenset(v for v in C if y[v] == 0)
        if not O and C.isdisjoint(high):
            pure.append(C)
            continue
        Z = frozenset(v for v in C if y[v] == -1).difference(*groups)
        if C.isdisjoint(high):
            assert len(O) == len(groups) + 1
            blocks.append((O, tuple(groups), Z))
        else:
            assert len(C & high) == 1 and len(O) == len(groups)
            balanced_O.update(O)
            balanced_groups.extend(groups)
            balanced_Z.update(Z)
    assert len(high) == len(pure)
    return {"K": K, "U": U, "high": high, "pure": tuple(pure),
            "blocks": tuple(blocks),
            "balanced": (frozenset(balanced_O), tuple(balanced_groups), frozenset(balanced_Z))}
