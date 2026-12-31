"""Binary interval-union matching table for mod_force.md.

Vertices are numbered along a concatenation of specified spanning paths.
A reduced run cap gives only the residues found. To certify completeness
one needs the proven cap, a separate upper bound, or cap >= n // 2.
"""

from collections import defaultdict


def runs(mask):
    return bin(mask & ~(mask << 1)).count("1")


def table(n, edges, q, cap):
    """Return mod-q residues with witnesses (tuples of edge indices).

    Each edge is (u, v, cost), 0 <= u, v < n, with u != v. Parallel
    edges are allowed. Any cap supports positive certificates.
    """
    if not all(isinstance(x, int) for x in (n, q, cap)):
        raise TypeError("n, q and cap must be integers")
    if n < 0 or q < 1 or cap < 0:
        raise ValueError("invalid parameter")
    if n % 2:
        return {}
    if n == 0:
        return {0: ()}
    by_size = [defaultdict(dict) for _ in range(n // 2 + 1)]
    for i, (u, v, w) in enumerate(edges):
        if not all(isinstance(x, int) for x in (u, v, w)):
            raise TypeError("endpoints and weight must be integers")
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("invalid edge")
        mask = (1 << u) | (1 << v)
        if runs(mask) <= cap:
            by_size[1][mask].setdefault(w % q, (i,))
    for total in range(2, n // 2 + 1):
        target = by_size[total]
        for size in range(1, total // 2 + 1):
            for a, left in by_size[size].items():
                for b, right in by_size[total-size].items():
                    if a & b or (size * 2 == total and b < a):
                        continue
                    m = a | b
                    if runs(m) > cap:
                        continue
                    out = target[m]
                    if len(out) == q:
                        continue
                    for ra, x in left.items():
                        for rb, y in right.items():
                            residue = (ra + rb) % q
                            if residue not in out:
                                out[residue] = x + y
                        if len(out) == q:
                            break
    return by_size[-1].get((1 << n) - 1, {})
