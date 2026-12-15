"""Exact Matching by counting complete bipartite blocks. See README.md.

This executable uses line search plus enumeration, not the theoretical
fixed-parameter integer program. For d free counts the outer loop may have
(n+1)**max(0,d-1) iterations. Use --line-only to avoid that loop.
"""

import argparse
import json
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import ceil, floor, gcd, lcm

import networkx as nx


def _pair(u, v):
    return (u, v) if u < v else (v, u)


def _parse(case):
    if not isinstance(case, dict) or set(case) != {"n", "edges", "r"}:
        raise ValueError("expected n, edges, r")
    n, k = case["n"], case["r"]
    if type(n) is not int or n < 0 or type(k) is not int or not isinstance(case["edges"], list):
        raise ValueError("expected nonnegative integer n, integer r and an edge list")
    by_color = ({}, {})
    for i, e in enumerate(case["edges"]):
        if not isinstance(e, (list, tuple)) or len(e) != 3 or not all(type(x) is int for x in e):
            raise ValueError(f"invalid edge {i}")
        u, v, c = e
        if not (0 <= u < n and 0 <= v < n and u != v and c in (0, 1)):
            raise ValueError(f"bad vertex or color at edge {i}")
        by_color[c].setdefault(_pair(u, v), i)  # retain an original index
    return n, k, by_color


def rectangles(edges):
    """Partition one color into bicliques by grouping equal open neighborhoods.

    Two such vertices cannot be adjacent. Process twin classes in order and
    charge an edge to the earlier class. Finding a minimum cover is unnecessary.
    """
    neighbors = defaultdict(set)
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    groups = defaultdict(list)
    for u in sorted(neighbors):
        groups[tuple(sorted(neighbors[u]))].append(u)
    seen = set()
    result = []
    for adj, group in groups.items():
        rest = tuple(v for v in adj if v not in seen)
        if rest:
            result.append((tuple(group), rest))
        seen.update(group)
    return result


def _validated(blocks, red):
    """Allow overlaps, but never silently fill in a missing pair."""
    covered = set()
    clean = []
    for left, right in blocks:
        left, right = tuple(sorted(set(left))), tuple(sorted(set(right)))
        if not left or not right or not set(left).isdisjoint(right):
            raise ValueError("each block needs two nonempty disjoint shores")
        if any(type(v) is not int for v in left + right):
            raise ValueError("expected integer vertices")
        covered.update(_pair(u, v) for u in left for v in right)
        clean.append((left, right))
    if covered != red.keys():
        raise ValueError("the blocks must cover exactly the red pairs")
    return clean


def _balances(n, blue, blocks, k):
    """Columns are block counts, followed by the right-hand side."""
    t = len(blocks)
    yield [1] * t + [k]
    graph = nx.Graph()
    graph.add_nodes_from(range(n + 2 * t))
    graph.add_edges_from(blue)
    for i, block in enumerate(blocks):
        for j, shore in enumerate(block):
            graph.add_edges_from((n + 2 * i + j, v) for v in shore)
    for component in nx.connected_components(graph):
        try:
            side = nx.bipartite.color(graph.subgraph(component))
        except nx.NetworkXError:  # an odd cycle leaves no signed balance
            continue
        row = [0] * (t + 1)
        for v, bit in side.items():
            sign = 1 if bit else -1
            if v < n:
                row[-1] -= sign
            else:
                row[(v - n) // 2] += sign
        yield row


def _eliminate(rows, t):
    """Reduced echelon form over Q. Return None for inconsistent equations."""
    pivots = {}
    for source in rows:
        row = list(map(Fraction, source))
        for i, base in pivots.items():
            if row[i]:
                row = [x - row[i] * y for x, y in zip(row, base, strict=True)]
        p = next((i for i in range(t) if row[i]), None)
        if p is None:
            if row[-1]:
                return None
            continue
        row = [x / row[p] for x in row]
        for i, base in pivots.items():
            if base[p]:
                pivots[i] = [x - base[p] * y for x, y in zip(base, row, strict=True)]
        pivots[p] = row
    return pivots


def _progression(forms, caps, hi):
    """Integer z in [0,hi] with 0 <= a*z+b <= cap integral in every row."""
    lo, residue, step = 0, 0, 1
    for (a, b), cap in zip(forms, caps, strict=True):
        if not a:
            if b.denominator != 1 or not 0 <= b <= cap:
                return range(0)
            continue
        u, v = -b / a, (cap - b) / a
        lo, hi = max(lo, ceil(min(u, v))), min(hi, floor(max(u, v)))
        if lo > hi:
            return range(0)
        # With z = residue + step*j the integrality condition is linear in j.
        den = lcm(a.denominator, b.denominator)
        A, B = int(a * den) * step, int((a * residue + b) * den)
        g = gcd(A, den)
        if B % g:
            return range(0)
        modulus = den // g
        if modulus != 1:
            j = (-B // g * pow(A // g, -1, modulus)) % modulus
            residue += step * j
            step *= modulus
    return range(lo + (residue - lo) % step, hi + 1, step)


def _lines(pivots, free, caps):
    """Enumerate all but the widest free coordinate, then keep a lattice line."""
    prefix, last = free[:-1], (free[-1] if free else None)
    for values in product(*(range(caps[i] + 1) for i in prefix)):
        forms = [(Fraction(1), Fraction(0))] * len(caps)
        for i, value in zip(prefix, values, strict=True):
            forms[i] = (Fraction(0), Fraction(value))
        for p, row in pivots.items():
            constant = row[-1] - sum(
                row[i] * value for i, value in zip(prefix, values, strict=True)
            )
            forms[p] = (-row[last] if free else Fraction(0), constant)
        line = _progression(forms, caps, caps[last] if free else 0)
        if line:
            yield forms, line


def _probe(n, blue, red, blocks, counts):
    """Return (uncovered vertices, original edge indices if perfect)."""
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(blue)
    slots = []
    offset = n
    for count, block in zip(counts, blocks, strict=True):
        sides = []
        for shore in block:
            copies = range(offset, offset + count)
            graph.add_edges_from((slot, v) for slot in copies for v in shore)
            sides.append(copies)
            offset += count
        slots.append(sides)
    pairs = nx.max_weight_matching(graph, maxcardinality=True)
    deficit = len(graph) - 2 * len(pairs)
    if deficit:
        return deficit, None
    mate = {}
    witness = []
    for u, v in pairs:
        if max(u, v) < n:
            witness.append(blue[_pair(u, v)])
        else:
            mate[max(u, v)] = min(u, v)
    for left, right in slots:
        for u, v in zip(left, right, strict=True):
            witness.append(red[_pair(mate[u], mate[v])])
    return 0, sorted(witness)


def _minimum(seq, value):
    """Minimize a discrete convex function on a nonempty progression."""
    lo, hi = 0, len(seq) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        v = value(seq[mid])
        if v == 0:
            return seq[mid]
        if v <= value(seq[mid + 1]):
            hi = mid
        else:
            lo = mid + 1
    return seq[lo]


def solve(case, *, blocks=None, line_only=False):
    """Return yes, witness and diagnostics. A skipped high dimension gives yes=None."""
    n, k, (blue, red) = _parse(case)
    blocks = rectangles(red) if blocks is None else _validated(blocks, red)
    result = {
        "yes": False,
        "witness": None,
        "blocks": len(blocks),
        "dimension": None,
        "lines": 0,
        "matching_calls": 0,
    }
    if n % 2 or not 0 <= k <= n // 2:
        return result
    caps = [min(k, len(s), len(t)) for s, t in blocks]
    pivots = _eliminate(_balances(n, blue, blocks, k), len(blocks))
    if pivots is None:
        return result
    free = sorted((i for i in range(len(blocks)) if i not in pivots), key=caps.__getitem__)
    result["dimension"] = len(free)
    if line_only and len(free) > 1:
        result["yes"] = None
        return result

    for forms, line in _lines(pivots, free, caps):
        result["lines"] += 1
        witness, probes = _search(n, blue, red, blocks, forms, line)
        result["matching_calls"] += probes
        if witness is not None:
            result.update(yes=True, witness=witness)
            return result
    return result


def _search(n, blue, red, blocks, forms, line):
    cache = {}

    def value(z):
        if z not in cache:
            counts = [int(a * z + b) for a, b in forms]
            cache[z] = _probe(n, blue, red, blocks, counts)
        return cache[z][0]

    # Alternate lattice points have fixed parity in EVERY coordinate.
    for subseq in (line[::2], line[1::2]):
        if not subseq:
            continue
        z = _minimum(subseq, value)
        if value(z) == 0:
            return cache[z][1], len(cache)
    return None, len(cache)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="?", type=argparse.FileType("r"), default=sys.stdin)
    parser.add_argument("--line-only", action="store_true", help="return null for yes if d > 1")
    args = parser.parse_args()
    try:
        print(json.dumps(solve(json.load(args.case), line_only=args.line_only)))
    except (ValueError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
