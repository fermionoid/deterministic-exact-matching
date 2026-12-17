"""Exact Matching to odd gaps in two cyclic orders. See odd-cycles.md.

All vertex, label and edge indices start at zero. Only the standard library
is used. Call reduce_graph(n, edges, r) and then permutation(), lift(edge_ids)
or project(kept_labels) on its result.
"""

from dataclasses import dataclass
from operator import index


def _pair(u, v):
    return (u, v) if u < v else (v, u)


def _paths(h, edges):
    """List every component of a path forest, including singletons."""
    adj = [[] for _ in range(h)]
    for a, b in edges:
        a, b = index(a), index(b)
        if not (0 <= a < h and 0 <= b < h and a != b):
            raise ValueError("invalid forest edge")
        adj[a].append(b)
        adj[b].append(a)
        if len(adj[a]) > 2 or len(adj[b]) > 2:
            raise ValueError("branch in path forest")
    paths = []
    seen = set()
    for v in range(h):
        if v in seen or len(adj[v]) == 2:
            continue
        path = []
        while v is not None:
            seen.add(v)
            path.append(v)
            v = next((u for u in adj[v] if u not in seen), None)
        paths.append(path)
    if len(seen) != h:
        raise ValueError("cycle in path forest")
    return paths


def close_forests(h, first, second, cutoff):
    """Complete two path forests. Output size depends on the numeric cutoff."""
    h, cutoff = index(h), index(cutoff)
    if h < 1 or cutoff < 0:
        raise ValueError("expected a nonempty core and a nonnegative cutoff")
    a, b = _paths(h, first), _paths(h, second)
    spacing = 4 * (cutoff + 2)
    m = spacing * (len(a) + len(b))
    # E_i = h + 2i, O_i = E_i + 1. Insert the paths at distinct multiples
    # of spacing. The last E_(i+1) on the second side wraps around to E_0.
    left, right = [], []
    for i in range(m):
        j, remainder = divmod(i, spacing)
        even, odd = h + 2 * i, h + 2 * i + 1
        left.append(odd)
        if not remainder and j < len(a):
            left.extend(a[j])
        left.append(even)
        right.append(h + 2 * ((i + 1) % m))
        if not remainder and j >= len(a):
            right.extend(b[j - len(a)])
        right.append(odd)
    return tuple(left), tuple(right)


def _pairs(order, kept):
    """Pair all omitted labels in each gap, including the wraparound gap."""
    start = next(i for i, label in enumerate(order) if label in kept)
    pending = None
    result = set()
    for j in range(start + 1, start + len(order) + 1):
        v = order[j % len(order)]
        if v in kept:
            if pending is not None:
                raise ValueError("even gap between kept labels")
        elif pending is None:
            pending = v
        else:
            result.add(_pair(pending, v))
            pending = None
    return result


@dataclass(frozen=True)
class Reduction:
    n: int
    edges: tuple
    target: int
    width: int
    first: tuple
    second: tuple
    ports: tuple

    @property
    def h(self):
        return self.n * self.width + 1

    @property
    def t(self):
        return (self.width + 1) * (self.n // 2) + 2 * self.target

    def _orders(self):
        return close_forests(self.h, self.first, self.second, self.t)

    def permutation(self):
        """Return (pi, k) for the orders range(len(pi)) and pi."""
        left, right = self._orders()
        rename = {x: i for i, x in enumerate(left)}
        return tuple(rename[x] for x in right), len(left) - self.t

    def omitted_core(self, edge_ids):
        """Validate the source witness and return its omitted core labels."""
        selected = tuple(map(index, edge_ids))
        if any(i < 0 or i >= len(self.edges) for i in selected):
            raise ValueError("invalid edge ID")
        endpoints = [v for i in selected for v in self.edges[i][:2]]
        if (
            sorted(endpoints) != list(range(self.n))
            or sum(self.edges[i][2] for i in selected) != self.target
        ):
            raise ValueError("expected a perfect matching at the requested target")
        omitted = set()
        for i in selected:
            for a in self.ports[i]:
                omitted.update(range(a, (a // self.width + 1) * self.width))
        return omitted

    def lift(self, edge_ids):
        """Map a source solution to a sorted tuple of kept positions."""
        omitted = self.omitted_core(edge_ids)
        left, _ = self._orders()
        return tuple(i for i, label in enumerate(left) if label not in omitted)

    def project(self, kept_labels):
        """Validate both cyclic orders and return sorted original edge IDs."""
        left, right = self._orders()
        ids = tuple(map(index, kept_labels))
        if (
            len(ids) != len(left) - self.t
            or len(set(ids)) != len(ids)
            or any(i < 0 or i >= len(left) for i in ids)
        ):
            raise ValueError("invalid kept positions")
        kept = {left[i] for i in ids}
        used = _pairs(left, kept)
        _pairs(right, kept)
        selected = tuple(i for i, e in enumerate(self.ports) if e in used)
        if self.omitted_core(selected) != set(range(len(left))) - kept:
            raise ValueError("invalid projection")
        return selected


def reduce_graph(n, edges, r):
    """Reduce a red-blue multigraph on range(n), with triples (u, v, red).

    Loops are ignored. Parallel edges retain their indices in the input.
    Trivial cases use a one-label core. Its sole possible omission count
    below three is zero, since the core has no edges.
    """
    n, r = index(n), index(r)
    if n < 0:
        raise ValueError("negative vertex count")
    edges = tuple(tuple(map(index, e)) for e in edges)
    degree = {}
    for u, v, red in edges:
        if not (0 <= u < n and 0 <= v < n and red in (0, 1)):
            raise ValueError("invalid edge")
        if u != v:
            for x in (u, v):
                degree[x] = degree.get(x, 0) + 1
    if not n or n % 2 or n != len(degree) or not 0 <= r <= n // 2:
        # An empty source at target zero has just the empty matching.
        # Every other case here has no matching. Use t = 0 or 2 respectively.
        return Reduction(0, (), int(n != 0 or r != 0), 1, (), (), ())

    q = max(n // 2 + 1, 2 * max(degree.values()) + 2)
    width = 2 * q + 1
    first, second = [], []
    for u in range(n):
        base = u * width
        for j in range(width - 1):
            side = first if j % 2 else second
            side.append((base + j, base + j + 1))
        if u % 2:
            second.append((base - 1, base + width - 1))

    used = [set() for _ in range(n)]
    ports = []
    for u, v, red in edges:
        if u == v:
            ports.append(None)
            continue
        a = next(
            x
            for x in range(1, q + 1)
            if x not in used[u] and q + red - x not in used[v]
        )
        b = q + red - a
        used[u].add(a)
        used[v].add(b)
        e = _pair((u + 1) * width - 1 - 2 * a, (v + 1) * width - 1 - 2 * b)
        ports.append(e)
        first.append(e)
    return Reduction(n, edges, r, width, tuple(first), tuple(second), tuple(ports))
