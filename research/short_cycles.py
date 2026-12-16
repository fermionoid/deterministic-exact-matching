"""A direct deterministic search for Exact Matching in bipartite graphs.

Research draft · Awaiting independent review.
The default cap comes from the proof. An explicitly smaller cap may miss
attainable totals. A supplied pair of shores can be indexed independently.
"""
from dataclasses import dataclass
from itertools import combinations
from math import isqrt

from span_flow import assignment
from residue_window import pin_bound


@dataclass(frozen=True)
class Limits:
    a: int
    levels: int
    radius: int
    prefix: int
    suffix: int
    budget: int


def parameters(n):
    if n == 0:
        return Limits(1, 1, 1, 3, 3, 0)
    a = 1 + isqrt(isqrt(n-1))
    levels = (2*n-1).bit_length()
    h = a * levels
    p = 2*h + 1
    q = 2*h + a*a
    bound = (2*q - 1)*p + (p-1)*q + 5*n*levels//a
    return Limits(a, levels, h, p, q, min(n, bound))


def validate(n, E):
    if not isinstance(n, int) or n < 0:
        raise ValueError("bad side size")
    for u, v, w in E:
        if not (0 <= u < n and 0 <= v < n and w in (0, 1)):
            raise ValueError("expected two indices and one color bit")


def decode(n, E, pins, prefix, sign):
    """Force edge indices, minimize the prefix lexicographically, then the count.

    Among all extensions, the primary comparison uses input edge index in
    each row of the prefix. For sign=-1 the secondary objective is maximum.
    """
    if not 0 <= prefix <= n or sign not in (-1, 1):
        raise ValueError("invalid decoder options")
    pins = tuple(pins)
    left, right = set(), set()
    for i in pins:
        u, v, _ = E[i]
        if u in left or v in right:
            return None
        left.add(u)
        right.add(v)
    rows = {v: i for i, v in enumerate(x for x in range(n) if x not in left)}
    cols = {v: i for i, v in enumerate(x for x in range(n) if x not in right)}
    radix = len(E) + 1
    factor = [(n + 1) * radix**(prefix-1-u) for u in range(prefix)]
    mapping, costs = [], []
    for i, (u, v, w) in enumerate(E):
        if u in rows and v in cols:
            c = sign * w
            if u < prefix:
                c += i * factor[u]
            mapping.append(i)
            costs.append((rows[u], cols[v], c))
    sol = assignment(n-len(pins), costs)
    if sol is None:
        return None
    return tuple(sorted(pins + tuple(mapping[i] for i in sol.ids)))


def weight(E, M):
    return sum(E[i][2] for i in M)


def verify(n, E, M):
    if (len(M) != n or any(i < 0 or i >= len(E) for i in M)
            or {E[i][0] for i in M} != set(range(n))
            or {E[i][1] for i in M} != set(range(n))):
        raise ValueError("invalid matching")
    return weight(E, M)


def all_totals(n, E, *, cap=None, target=None):
    """Return witnesses. No matching or count oracle is required.

    The full enumeration is a worst-case algorithm. Supply target to stop
    at the first witness, or cap to study the initial part of the search.
    """
    validate(n, E)
    if target is not None and not (0 <= target <= n):
        return {}
    positions = tuple(dict.fromkeys(map(tuple, E)))
    if len(positions) != len(E):
        first = {}
        for i, edge in enumerate(E):
            first.setdefault(tuple(edge), i)
        result = all_totals(n, positions, cap=cap, target=target)
        return {t: tuple(first[positions[i]] for i in M) for t, M in result.items()}
    bound = min(parameters(n).budget, pin_bound(n))
    if cap is not None:
        if cap < 0:
            raise ValueError("negative cap")
        bound = min(bound, cap)
    found = {}
    low = high = None
    for k in range(bound+1):
        for pins in combinations(range(len(E)), k):
            if len({E[i][0] for i in pins}) < k or len({E[i][1] for i in pins}) < k:
                continue
            if target is not None and not weight(E, pins) <= target <= weight(E, pins) + n - k:
                continue
            for prefix in range(n+1):
                for sign in (1, -1):
                    M = decode(n, E, pins, prefix, sign)
                    if M is None:
                        if not pins:
                            return {}
                        break
                    t = verify(n, E, M)
                    found.setdefault(t, M)
                    if target in found:
                        return found
                    if not pins and not prefix:
                        if sign == 1:
                            low = t
                        else:
                            high = t
                    if high is not None and (
                        len(found) == high-low+1 or
                        (target is not None and not low <= target <= high)
                    ):
                        return found
                else:
                    continue
                break
    return found


def solve(instance, *, cap=None):
    """Use the repository's undirected JSON format. Reject nonbipartite input."""
    n, edges, target = instance["n"], instance["edges"], instance["r"]
    adj = [[] for _ in range(n)]
    for u, v, c in edges:
        if not (0 <= u < n and 0 <= v < n and u != v and c in (0, 1)):
            raise ValueError("invalid edge")
        adj[u].append(v)
        adj[v].append(u)
    side = {}
    for s in range(n):
        if s in side:
            continue
        side[s] = 0
        todo = [s]
        for v in todo:
            for w in adj[v]:
                if w not in side:
                    side[w] = side[v] ^ 1
                    todo.append(w)
                elif side[w] == side[v]:
                    raise ValueError("requires a bipartite graph")
    L = {v: i for i, v in enumerate(x for x in range(n) if not side[x])}
    R = {v: i for i, v in enumerate(x for x in range(n) if side[x])}
    if len(L) != len(R):
        return {"status": "no"}
    E = [(L[v], R[u], c) if side[u] else (L[u], R[v], c) for u, v, c in edges]
    result = all_totals(len(L), E, cap=cap, target=target)
    if target in result:
        return {"status": "yes", "matching": result[target]}
    if cap is None or cap >= min(parameters(len(L)).budget, pin_bound(len(L))):
        return {"status": "no"}
    return {"status": "unknown"}


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file")
    parser.add_argument("--cap", type=int)
    args = parser.parse_args()
    with open(args.file, encoding="utf-8") as f:
        print(json.dumps(solve(json.load(f), cap=args.cap), sort_keys=True))
