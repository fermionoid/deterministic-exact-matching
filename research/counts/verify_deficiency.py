"""Check the parity-class formula by matching DP on both sides (Python 3.9+)."""

import sys
from functools import lru_cache
from itertools import combinations, product


def add_edge(adj, u, v):
    adj[u] |= 1 << v
    adj[v] |= 1 << u


@lru_cache(maxsize=2048)
def deficit(base, groups, removed=0, cliques=False):
    """Expand the graph, then minimize the number left unmatched."""
    adj = list(base)
    for neighborhood, size in groups:
        start = len(adj)
        for v in range(start, start + size):
            adj.append(0)
            for u in range(len(base)):
                if neighborhood >> u & 1:
                    add_edge(adj, u, v)
            if cliques:
                for u in range(start, v):
                    add_edge(adj, u, v)

    @lru_cache(None)
    def solve(vertices):
        if not vertices:
            return 0
        v = vertices.bit_length() - 1
        rest = vertices ^ (1 << v)
        best = 1 + solve(rest)
        choices = adj[v] & rest
        while choices and best > 0:
            u = choices & -choices
            best = min(best, solve(rest ^ u))
            choices ^= u
        return best

    answer = solve(((1 << len(adj)) - 1) & ~removed)
    solve.cache_clear()
    return answer


def pieces(base, neighborhoods, parity):
    for a in product((-1, 0, 1), repeat=len(parity)):
        x = 0
        groups = []
        for sign, mask, bit in zip(a, neighborhoods, parity):
            if sign == 1:
                x |= mask
            elif sign == 0:
                size = bin(mask).count("1") + 1
                groups.append((mask, size + ((size - bit) % 2)))
        constant = deficit(base, tuple(groups), x, True) - bin(x).count("1")
        yield a, constant


def check(n, q, limit):
    edges = list(combinations(range(n), 2))
    count = 0
    for bits in range(1 << len(edges)):
        base = [0] * n
        for i, (u, v) in enumerate(edges):
            if bits >> i & 1:
                add_edge(base, u, v)
        base = tuple(base)
        for masks in product(range(1 << n), repeat=q):
            for parity in product((0, 1), repeat=q):
                forms = list(pieces(base, masks, parity))
                for y in product(*(range(p, limit + 1, 2) for p in parity)):
                    lhs = deficit(base, tuple(zip(masks, y)))
                    rhs = max(b + sum(s * m for s, m in zip(a, y)) for a, b in forms)
                    if lhs != rhs:
                        raise AssertionError((n, edges, bits, masks, y, lhs, rhs))
                    count += 1
    return count


if __name__ == "__main__":
    total = 0
    bound = 6 if "--extended" in sys.argv else 5
    for q in range(4):
        for n in range(bound + 1 - q):
            count = check(n, q, 5)
            print("base", n, "types", q, "cases", count, flush=True)
            total += count
    print("total", total)
