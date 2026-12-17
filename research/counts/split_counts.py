"""Try block_counts on the pieces at a small vertex separator.

The default is a polynomial-time partial test. A null decision is unresolved.
A supplied separator can be larger than two, with exponential cost in its size.
"""

import argparse
import json
import sys

import networkx as nx

from block_counts import _parse
from block_counts import solve as line_solve


def _pieces(graph, boundary):
    return list(nx.connected_components(graph.subgraph(set(graph) - set(boundary))))


def _cut(graph):
    """Pick a balanced cut, not necessarily the one of lowest local dimension."""
    if not graph or not nx.is_connected(graph):
        return ()
    choices = {(v,) for v in nx.articulation_points(graph)}
    for u in graph:
        rest = graph.subgraph(set(graph) - {u})
        choices.update(tuple(sorted((u, v))) for v in nx.articulation_points(rest))

    def score(boundary):
        return max(map(len, _pieces(graph, boundary)), default=0), len(boundary), boundary

    return min(choices, key=score, default=())


def _keep(table, key, witness):
    # An actual witness takes precedence over a possible but unresolved state.
    if table.get(key) is None:
        table[key] = witness


def _combine(old, new, k):
    out = {}
    for (used, i), a in old.items():
        for (part, j), b in new.items():
            if used & part or i + j > k:
                continue
            w = None if a is None or b is None else a + b
            _keep(out, (used | part, i + j), w)
    return out


def solve(case, boundary=None):
    """Match disjoint subsets of boundary in the pieces and the boundary itself."""
    n, k, _ = _parse(case)
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(e[:2] for e in case["edges"])
    result = {
        "method": "split",
        "yes": False,
        "witness": None,
        "boundary": [],
        "matching_calls": 0,
        "unresolved_queries": 0,
        "max_local_dimension": 0,
    }
    if n % 2 or not 0 <= k <= n // 2:
        return result
    if boundary is None:
        direct = line_solve(case, line_only=True)
        boundary = () if direct["yes"] is not None else _cut(graph)
        if direct["yes"] is not None or (not boundary and nx.is_connected(graph)):
            result.update(direct)
            result.update(
                method="direct",
                max_local_dimension=direct["dimension"] or 0,
                unresolved_queries=int(direct["yes"] is None),
            )
            return result
    if any(type(v) is not int or v not in graph for v in boundary):
        raise ValueError("invalid separator")
    boundary = sorted(set(boundary))
    result["boundary"] = boundary
    limit = 1 << len(boundary)
    states = {(0, 0): []}
    # The final empty component takes care of edges internal to the separator.
    for component in _pieces(graph, boundary) + [set()]:
        table = {}
        for mask in range(limit):
            chosen = [v for i, v in enumerate(boundary) if mask >> i & 1]
            vertices = sorted(component) + chosen
            if len(vertices) % 2:
                continue
            number = {v: i for i, v in enumerate(vertices)}
            edges, original = [], []
            for i, (u, v, c) in enumerate(case["edges"]):
                if u not in number or v not in number:
                    continue
                if component and u not in component and v not in component:
                    continue
                edges.append([number[u], number[v], c])
                original.append(i)
            for count in range(min(k, len(vertices) // 2) + 1):
                local = line_solve({"n": len(vertices), "edges": edges, "r": count}, line_only=True)
                result["matching_calls"] += local["matching_calls"]
                result["max_local_dimension"] = max(
                    result["max_local_dimension"], local["dimension"] or 0
                )
                if local["yes"] is None:
                    result["unresolved_queries"] += 1
                    table[mask, count] = None
                elif local["yes"]:
                    table[mask, count] = [original[j] for j in local["witness"]]
        states = _combine(states, table, k)
        if not states:
            return result
    target = (limit - 1, k)
    if target in states:
        witness = states[target]
        result.update(yes=None if witness is None else True, witness=witness)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="?", type=argparse.FileType("r"), default=sys.stdin)
    parser.add_argument("--boundary", type=int, nargs="*", help="use these vertices for the split")
    args = parser.parse_args()
    try:
        print(json.dumps(solve(json.load(args.case), args.boundary)))
    except (ValueError, TypeError) as exc:
        parser.error(str(exc))
