"""Wrap a half-target Exact Matching instance in a bounded-degree expander.

Input edges (u, v, w) use colors 0 (blue) and 1 (red). Blue edges are
exactly (2i, 2i+1), red components are paths on two or four vertices.
Different colors may be parallel. The original edges retain their IDs.

Each new triangle requires one of the equally many hubs. Thus no hub can
be spent on a cloud path, a host link or a core attachment. On each ring
the choice of own or next hub propagates, giving a red count of 0 or 10P.
The half target activates precisely one of the two rings. The matching
polynomial by red count is multiplied by (1 + z**(10P))**2.
"""

from dataclasses import dataclass
from math import isqrt


def _check_core(k, edges):
    if not isinstance(k, int) or k <= 0 or k % 2:
        raise ValueError("k must be positive and even")
    blue = [False] * k
    red = [[] for _ in range(2 * k)]
    for u, v, w in edges:
        if (not all(isinstance(i, int) for i in (u, v, w))
                or not (0 <= u < 2*k and 0 <= v < 2*k)
                or u == v or w not in (0, 1)):
            raise ValueError("invalid colored edge")
        if not w:
            if (u ^ 1) != v or blue[u // 2]:
                raise ValueError("wrong or repeated blue pair")
            blue[u // 2] = True
        else:
            red[u].append(v)
            red[v].append(u)
    if not all(blue):
        raise ValueError("missing blue pair")
    seen = [False] * (2 * k)
    for root in range(2 * k):
        if seen[root]:
            continue
        stack = [root]
        seen[root] = True
        size = degree = 0
        while stack:
            u = stack.pop()
            size += 1
            degree += len(red[u])
            if len(red[u]) > 2:
                raise ValueError("red degree exceeds two")
            for v in red[u]:
                if not seen[v]:
                    seen[v] = True
                    stack.append(v)
        if size not in (2, 4) or degree != 2 * (size - 1):
            raise ValueError("expected red components P2 or P4")


def _witness(n, edges, matching, target):
    used = bytearray(n)
    chosen = bytearray(len(edges))
    count = cost = 0
    for e in matching:
        if not isinstance(e, int) or not 0 <= e < len(edges):
            raise ValueError("invalid edge ID")
        u, v, w = edges[e]
        if used[u] or used[v]:
            raise ValueError("matching repeats a vertex")
        used[u] = used[v] = chosen[e] = 1
        count += 1
        cost += w
    if 2 * count != n or cost != target:
        raise ValueError("expected a perfect matching of the target cost")
    return tuple(i for i, yes in enumerate(chosen) if yes)


@dataclass(frozen=True)
class Wrapped:
    k: int
    original: tuple
    side: int
    clouds: int
    n: int
    edges: tuple
    target: int

    def lift(self, matching, active=0):
        """Lift core edge IDs, making ring active (0 or 1) red."""
        if active not in (0, 1):
            raise ValueError("active must be 0 or 1")
        result = list(_witness(2*self.k, self.original, matching, self.k // 2))
        length = 5 * self.clouds
        for t in range(2 * length):
            start = len(self.original) + 5*t + (3 if t // length == active else 0)
            result.extend((start, start + 1))
        return tuple(result)

    def project(self, matching):
        """Validate wrapped edge IDs and return their original core IDs."""
        ids = _witness(self.n, self.edges, matching, self.target)
        core = (e for e in ids if e < len(self.original))
        return _witness(2*self.k, self.original, core, self.k // 2)


def build(k, edges):
    """Return a Wrapped instance. Building and translating witnesses take O(k+m)."""
    original = tuple(tuple(edge) for edge in edges)
    _check_core(k, original)
    side = isqrt(k - 1) + 1
    clouds = side * side
    length = 5 * clouds
    out = list(original)

    def hub(t):
        return 2*k + 4*t

    # Keep the five edges of each unit consecutive for lift(). The two
    # rings split in the middle of a cloud when the side length is odd.
    for t in range(2 * length):
        h = hub(t)
        a, b, c = h + 1, h + 2, h + 3
        nxt = t + 1 if (t + 1) % length else t + 1 - length
        out.extend(((h, a, 0), (b, c, 0), (a, b, 0),
                    (a, c, 1), (b, hub(nxt), 1)))

    for i in range(clouds):
        for j in range(9):
            out.append((hub(10*i+j), hub(10*i+j+1), 0))
        if i < k:
            out.extend(((hub(10*i), 2*i, 0), (hub(10*i), 2*i+1, 1)))

    # Each of the four MGG maps is a permutation. Use fresh ports at both
    # ends of every non-loop occurrence, including parallel host links.
    ports = [0] * clouds
    for i in range(clouds):
        x, y = divmod(i, side)
        for bit in (0, 1):
            for j in (((x + 2*y + bit) % side) * side + y,
                      x * side + (y + 2*x + bit) % side):
                if i == j:
                    continue
                ports[i] += 1
                ports[j] += 1
                out.append((hub(10*i+ports[i]), hub(10*j+ports[j]), 1))
    return Wrapped(k, original, side, clouds, 2*k + 40*clouds,
                   tuple(out), k // 2 + 10*clouds)
