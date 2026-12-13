"""Small exact-matching oracle. Uses exponential time and memory in the worst case."""
import argparse
from functools import lru_cache
import json
from pathlib import Path


def solve(instance):
    """Return all attainable red counts and, when possible, an edge-index witness."""
    if type(instance) is not dict or set(instance) != {"n", "r", "edges"}:
        raise ValueError("expected an object with keys n, r, edges")
    n, r, edges = instance["n"], instance["r"], instance["edges"]
    if type(n) is not int or n < 0 or type(r) is not int or type(edges) is not list:
        raise ValueError("n must be a nonnegative integer, r an integer, edges a list")
    adj = [[] for _ in range(n)]
    for index, edge in enumerate(edges):
        if type(edge) is not list or len(edge) != 3 or not all(type(v) is int for v in edge):
            raise ValueError(f"edge {index} must be [u, v, red] with integer entries")
        u, v, red = edge
        if not (0 <= u < n and 0 <= v < n and u != v and red in (0, 1)):
            raise ValueError(f"invalid endpoint or color at edge {index}")
        adj[min(u, v)].append((max(u, v), red, index))

    def choices(mask):
        u = (mask & -mask).bit_length() - 1
        for v, red, index in adj[u]:
            if mask & (1 << v):
                yield mask ^ (1 << u) ^ (1 << v), red, index

    @lru_cache(maxsize=None)
    def attainable(mask):
        # Bit j represents exactly j red edges. Match the least remaining vertex.
        if not mask:
            return 1
        bits = 0
        for rest, red, _ in choices(mask):
            bits |= attainable(rest) << red
        return bits

    mask = (1 << n) - 1
    bits = 0 if n % 2 else attainable(mask)
    counts = [i for i in range(n // 2 + 1) if bits & (1 << i)]
    witness = None
    if r in counts:
        witness = []
        while mask:
            for rest, red, index in choices(mask):
                if red <= r and attainable(rest) & (1 << (r - red)):
                    witness.append(index)
                    mask, r = rest, r - red
                    break
            else:
                raise AssertionError("witness reconstruction failed")
    return {"attainable": counts, "yes": witness is not None, "witness": witness}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(solve(json.loads(args.case.read_text(encoding="utf-8")))))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
