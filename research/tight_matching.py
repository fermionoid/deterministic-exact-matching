"""Exact red counts on the perfect matchings using as many base edges as possible.

Base edges have tag 0. Special red and special blue edges have tags 1 and 2.
We list only perfect matchings whose base edges form a maximum matching of
the base graph, and also test whether that restriction is automatic.
See gammoid.md for the proof, scope and the meaning of complete=False.
"""
from dataclasses import dataclass
from itertools import chain, combinations

import networkx as nx

from gammoid import Gammoid


BASE, RED, BLUE = 0, 1, 2


@dataclass(frozen=True)
class Result:
    required_special: int | None
    maximum_special: int | None
    complete: bool
    witnesses: dict
    statistics: dict


def _maximum(graph):
    return nx.max_weight_matching(graph, maxcardinality=True, weight="special")


def _exposure_graph(base, initial):
    """Gallai-Edmonds, then the alternating digraph of the component assignment."""
    freeable = {v for v in base
                if len(_maximum(base.subgraph(set(base)-{v}))) == len(initial)}
    neighbors = {x for v in freeable for x in base[v]}-freeable
    pieces = sorted(nx.connected_components(base.subgraph(freeable)), key=min)
    owner = {v: j for j, piece in enumerate(pieces) for v in piece}
    mate = {v: w for a, b in initial for v, w in ((a, b), (b, a))}
    taken = {x: owner[mate[x]] for x in neighbors}
    sources = set(range(len(pieces)))-set(taken.values())
    if len(sources) != len(base)-2*len(initial) or len(set(taken.values())) != len(taken):
        raise ArithmeticError("invalid component assignment")
    arcs = {(owner[u], taken[x]) for x in neighbors for u in base[x]
            if u in owner and owner[u] != taken[x]}
    return owner, Gammoid(len(pieces), arcs, sources)


def _read(n, rows):
    """Keep one index per base pair and maximize the special tag on full pairs."""
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative number of vertices")
    base, full = nx.Graph(), nx.Graph()
    base.add_nodes_from(range(n))
    full.add_nodes_from(range(n))
    for i, (u, v, tag) in enumerate(rows):
        if (not all(type(x) is int for x in (u, v, tag)) or
                not 0 <= u < n or not 0 <= v < n or u == v or tag not in (BASE, RED, BLUE)):
            raise ValueError("expected distinct endpoints in range and tag 0, 1 or 2")
        if tag == BASE and not base.has_edge(u, v):
            base.add_edge(u, v, eid=i, special=0)
        if tag != BASE or not full.has_edge(u, v):
            full.add_edge(u, v, special=int(tag != BASE))
    return base, full


def tight_spectrum(n, edges):
    """Return one witness per red total on the deficiency bound, using input indices.

    required_special = n/2 - maximum base matching size, for even n.
    maximum_special is None if the full graph has no perfect matching.
    complete says every perfect matching was covered by this restriction.
    A missing value when complete is false is NOT a general negative answer.
    """
    rows = tuple(tuple(e) for e in edges)
    base, full = _read(n, rows)
    if n % 2:
        return Result(None, None, True, {}, {})
    initial = _maximum(base)
    q = n//2-len(initial)
    maximum = _maximum(full)
    if len(maximum)*2 != n:
        return Result(q, None, True, {}, {})
    high = sum(full[u][v]["special"] for u, v in maximum)
    if q == 0:
        witness = tuple(sorted(base[u][v]["eid"] for u, v in initial))
        return Result(0, high, high == 0, {0: witness}, {})

    owner, network = _exposure_graph(base, initial)
    choices = []
    for tag in (RED, BLUE):
        ids = [j for j, (u, v, c) in enumerate(rows)
               if c == tag and u in owner and v in owner and owner[u] != owner[v]]
        pairs = [(owner[rows[j][0]], owner[rows[j][1]]) for j in ids]
        selected = network.representatives(pairs)
        choices.extend((ids[i], pairs[i], int(tag == RED)) for i in selected)
    stats = network.stats
    stats["representatives"] = len(choices)
    answers = {}
    # Only subsets of a parameter-bounded pool are tried. Partial sets
    # exceeding the rank of their endpoint components can be pruned.
    stack = [(0, (), (), 0)]
    while stack:
        pos, chosen, ends, red = stack.pop()
        stats["nodes"] += 1
        remaining = q-len(chosen)
        if all(k in answers for k in range(red, red+remaining+1)):
            continue
        if remaining == 0:
            covered = set(chain.from_iterable(rows[j][:2] for j in chosen))
            rest = _maximum(base.subgraph(set(range(n))-covered))
            if len(rest) != len(initial) or len(covered) != 2*q:
                raise ArithmeticError("component linkage gave an invalid completion")
            solution = tuple(sorted(chosen+tuple(base[a][b]["eid"] for a, b in rest)))
            answers[red] = solution
            continue
        for i in range(len(choices)-remaining, pos-1, -1):
            j, pair, color = choices[i]
            if network.extends(pair, ends):
                stack.append((i+1, chosen+(j,), ends+pair, red+color))
    return Result(q, high, high == q, answers, dict(stats))


def shore_example(blocks=3):
    """A family of nonbipartite red/blue graphs with red counts 0,2,...,2*blocks.

    In each block four groups of size three can each free one vertex.
    The base uses a triangle on every group. Special edges lift a square.
    """
    if type(blocks) is not int or blocks < 1:
        raise ValueError("positive number of blocks required")
    edges = []
    for i in range(blocks):
        start = 12*i
        for j in range(4):
            a = start+3*j
            b = start+3*((j+1) % 4)
            edges.extend([(a, a+1, BASE), (a+1, a+2, BASE), (a+2, a, BASE)])
            edges.extend((a+t, b, 1+j % 2) for t in range(3))
    return 12*blocks, edges


def special_spectrum(n, edges, specials):
    """All red totals at one prescribed count of special edges.

    At initial deficiency 2q, the bound is f(specials)*N^O(1+specials-q)
    when specials >= q. The exponent can grow with the excess.
    """
    rows = tuple(tuple(e) for e in edges)
    _read(n, rows)
    if type(specials) is not int:
        raise ValueError("expected an integer special-edge target")
    if n % 2 or not 0 <= specials <= n//2:
        return {}
    all_ids = tuple(range(len(rows)))
    all_nodes = tuple(range(n))

    def subgraph(vertices, ids):
        labels = {v: i for i, v in enumerate(vertices)}
        return tuple((labels[rows[j][0]], labels[rows[j][1]], rows[j][2])
                     for j in ids)

    def minimum(vertices, ids):
        # Complete the base graph with arbitrary unit-cost filler pairs.
        g = nx.Graph()
        g.add_nodes_from(vertices)
        g.add_edges_from(rows[i][:2] for i in ids if rows[i][2] == BASE)
        return len(vertices)//2-len(_maximum(g))

    def solve(vertices, ids, demand, lower):
        if not lower <= demand <= len(vertices)//2:
            return {}
        if demand == lower:
            restricted = tight_spectrum(len(vertices), subgraph(vertices, ids))
            return {k: tuple(ids[j] for j in sol)
                    for k, sol in restricted.witnesses.items()}

        table = {}
        improved = set()

        def force(taken):
            used = {v for i in taken for v in rows[i][:2]}
            if len(used) != 2*len(taken):
                return
            paid = sum(rows[i][2] != BASE for i in taken)
            red = sum(rows[i][2] == RED for i in taken)
            if paid > demand or demand-paid > len(vertices)//2-len(taken):
                return
            remaining = tuple(v for v in vertices if v not in used)
            candidates = tuple(i for i in ids if not used.intersection(rows[i][:2]))
            new_min = minimum(remaining, candidates)
            if new_min+paid <= lower:
                return
            if len(taken) == 1:
                improved.add(taken[0])
            for j, sol in solve(remaining, candidates, demand-paid, new_min).items():
                table.setdefault(red+j, tuple(sorted(taken+sol)))

        for i in ids:
            force((i,))
        # A pair containing an already tried improving singleton is redundant.
        for i, j in combinations([e for e in ids if e not in improved], 2):
            force((i, j))
        return table

    return solve(all_nodes, all_ids, specials, minimum(all_nodes, all_ids))
