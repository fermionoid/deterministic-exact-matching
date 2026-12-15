"""Count selected red endpoints per shore, using the line solver on a lift.

Input and witness use the original indices. By default return null when the
lift has more than one free variable. Pass --enumerate for the exact fallback.
"""

import argparse
import json
import sys

from block_counts import _pair, _parse, _validated
from block_counts import solve as block_solve


def by_neighborhood(red):
    """An edge between distinct red twin classes gives a complete block."""
    adj = {}
    for u, v in red:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    groups = {}
    for v in sorted(adj):
        groups.setdefault(tuple(sorted(adj[v])), []).append(v)
    owner = {}
    for members in groups.values():
        shore = tuple(members)
        owner.update(dict.fromkeys(shore, shore))
    return sorted({_pair(owner[u], owner[v]) for u, v in red})


def _lift(n, k, blue, blocks):
    """Original u -- (red) p -- (blue) q -- (blue) q' -- p' -- v."""
    size = n
    edges = [[u, v, 0] for u, v in blue]
    shores = sorted({shore for pair in blocks for shore in pair})
    lifted_blocks, terminals = [], {}
    for shore in shores:
        length = len(shore)
        p = tuple(range(size, size + length))
        q = tuple(range(size + length, size + 2 * length))
        size += 2 * length
        lifted_blocks.append((shore, p))
        terminals[shore] = q
        edges.extend([u, slot, 1] for u in shore for slot in p)
        edges.extend([a, b, 0] for a, b in zip(p, q, strict=True))
    for s, t in sorted({_pair(s, t) for s, t in blocks}):
        edges.extend([u, v, 0] for u in terminals[s] for v in terminals[t])
    return {"n": size, "r": 2 * k, "edges": edges}, lifted_blocks


def solve(case, *, blocks=None, line_only=True):
    n, k, (blue, red) = _parse(case)
    blocks = by_neighborhood(red) if blocks is None else _validated(blocks, red)
    if n % 2 or not 0 <= k <= n // 2:
        return block_solve(case, blocks=blocks, line_only=True)
    lifted, shores = _lift(n, k, blue, blocks)
    result = block_solve(lifted, blocks=shores, line_only=line_only)
    if not result["yes"]:
        return result
    mate = {}
    for j in result["witness"]:
        a, b, _ = lifted["edges"][j]
        mate[a], mate[b] = b, a
    terminal = {p + len(slots): mate[p] for _, slots in shores for p in slots if mate[p] < n}
    witness = [blue[u, mate[u]] for u in range(n) if u < mate[u] < n]
    for q, u in terminal.items():
        if q < mate[q]:
            witness.append(red[_pair(u, terminal[mate[q]])])
    result["witness"] = sorted(witness)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="?", type=argparse.FileType("r"), default=sys.stdin)
    parser.add_argument("--enumerate", action="store_true", help="allow exponential fallback")
    args = parser.parse_args()
    try:
        print(json.dumps(solve(json.load(args.case), line_only=not args.enumerate)))
    except (ValueError, TypeError) as exc:
        parser.error(str(exc))
