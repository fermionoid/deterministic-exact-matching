"""Parsimonious reduction in odd_permutation.md.  All label and edge IDs start at zero."""

from dataclasses import dataclass
from operator import index


def edge(a, b):
    return (a, b) if a < b else (b, a)


def paths(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        if not (0 <= a < n and 0 <= b < n and a != b):
            raise ValueError("not an edge of the forest")
        adj[a].append(b)
        adj[b].append(a)
    seen = set()
    out = []
    for v in range(n):
        if v in seen or len(adj[v]) > 1:
            continue
        row = []
        while True:
            row.append(v)
            seen.add(v)
            nxt = [w for w in adj[v] if w not in seen]
            if not nxt:
                break
            if len(nxt) != 1:
                raise ValueError("branch")
            v = nxt[0]
        out.append(tuple(row))
    if len(seen) != n or len(edges) + len(out) != n:
        raise ValueError("expected a path forest")
    return tuple(out)


def close_forests(h, A, B, t):
    """Return the two cyclic orders in the original label names."""
    h, t = index(h), index(t)
    A, B = (tuple(tuple(map(index, e)) for e in side) for side in (A, B))
    if h < 1 or t < 0:
        raise ValueError("empty core or negative cutoff")
    PA = paths(h, A)
    PB = paths(h, B)
    d = 4*(t+2)
    m = d*(len(PA)+len(PB))

    def Ev(i):
        return h+2*(i % m)

    def Od(i):
        return Ev(i)+1

    U, V = [], []
    for i in range(m):
        j, rem = divmod(i, d)
        U.append(Od(i))
        if not rem and j < len(PA):
            U.extend(PA[j])
        U.append(Ev(i))
        V.append(Ev(i+1))
        if not rem and j >= len(PA):
            V.extend(PB[j-len(PA)])
        V.append(Od(i))
    return tuple(U), tuple(V)


def within(order, omitted):
    """Unique pairs between consecutive kept positions. Return None if impossible."""
    first = next((i for i, x in enumerate(order) if x not in omitted), None)
    if first is None:
        return None
    j = first+1
    n = len(order)
    M = []
    while j < first+n:
        a = order[j % n]
        if a in omitted:
            b = order[(j+1) % n]
            if b not in omitted:
                return None
            M.append(edge(a, b))
            j += 2
        else:
            j += 1
    return tuple(M)


def _ids(values, size):
    row = tuple(sorted(map(index, values)))
    if len(set(row)) != len(row) or (row and not (0 <= row[0] <= row[-1] < size)):
        raise ValueError("invalid or repeated ID")
    return row


@dataclass(frozen=True)
class Instance:
    n: int
    edges: tuple
    target: int
    q: int
    t: int
    h: int
    A: tuple
    B: tuple
    ports: tuple

    def orders(self):
        return close_forests(self.h, self.A, self.B, self.t)

    def permutation(self):
        """The two orders are now range(D) and pi.  Require k kept positions."""
        U, V = self.orders()
        no = {x: i for i, x in enumerate(U)}
        return tuple(no[x] for x in V), len(U)-self.t

    def matching(self, selected):
        M = _ids(selected, len(self.edges))
        if (len(M)*2 != self.n or
            sorted(v for j in M for v in self.edges[j][:2]) != list(range(self.n)) or
            sum(self.edges[j][2] for j in M) != self.target):
            raise ValueError("expected an input target matching")
        return M

    def lift_core(self, selected):
        M = self.matching(selected)
        omitted = []
        w = 2*self.q+1
        for i in M:
            for a in self.ports[i]:
                omitted.extend(range(a, (a//w+1)*w))
        assert len(omitted) == self.t
        return frozenset(omitted)

    def lift(self, selected):
        """Output the kept label set in permutation() numbering."""
        omitted = self.lift_core(selected)
        U, _ = self.orders()
        return tuple(i for i, x in enumerate(U) if x not in omitted)

    def recover(self, pairs_A):
        chosen = set(pairs_A)
        return self.matching(j for j, e in enumerate(self.ports) if e in chosen)

    def project(self, kept):
        U, V = self.orders()
        K = _ids(kept, len(U))
        if len(K) != len(U)-self.t:
            raise ValueError("wrong kept size")
        omitted = set(range(len(U))) - {U[i] for i in K}
        PA = within(U, omitted)
        PB = within(V, omitted)
        if PA is None or PB is None:
            raise ValueError("wrong gap parity")
        return self.recover(PA)


def build(n, edges, r):
    """Loopless nontrivial inputs only. Use reduce_graph for preprocessing and original IDs."""
    n, r = map(index, (n, r))
    E = tuple(tuple(map(index, e)) for e in edges)
    if n <= 0 or n % 2 or not 0 <= r <= n//2 or n > 2*len(E):
        raise ValueError("handle trivial instances first")
    degree = [0]*n
    for u, v, c in E:
        if not (0 <= u < n and 0 <= v < n and u != v and c in (0, 1)):
            raise ValueError("bad edge")
        degree[u] += 1
        degree[v] += 1
    if not min(degree):
        raise ValueError("handle isolated vertices first")
    q = max(n//2+1, 2*max(degree)+2)
    w = 2*q+1
    t = (2*q+2)*(n//2)+2*r
    A, B, R = [], [], []
    used = [set() for _ in range(n)]
    for u in range(n):
        for i in range(2*q):
            a = u*w+i
            (A if i % 2 else B).append((a, a+1))
        if u % 2 == 1:
            B.append((u*w-1, (u+1)*w-1))
    for u, v, c in E:
        a = next(x for x in range(1, q+1) if x not in used[u] and q+c-x not in used[v])
        b = q+c-a
        used[u].add(a)
        used[v].add(b)
        R.append(edge((u+1)*w-1-2*a, (v+1)*w-1-2*b))
    A.extend(R)
    return Instance(n, E, r, q, t, n*w+1, tuple(A), tuple(B), tuple(R))


@dataclass(frozen=True)
class Reduction:
    """Wrapper around the nontrivial core with original multiedge indices."""
    instance: Instance
    original_ids: tuple
    trivial: bool

    def permutation(self):
        return self.instance.permutation()

    def lift(self, selected):
        selected = tuple(map(index, selected))
        if self.trivial:
            if selected or self.instance.target:
                raise ValueError("not a target matching of the original graph")
            return self.instance.lift((0,))
        ids = {e: i for i, e in enumerate(self.original_ids)}
        if any(e not in ids for e in selected):
            raise ValueError("bad edge ID or loop")
        return self.instance.lift(ids[e] for e in selected)

    def project(self, kept):
        M = self.instance.project(kept)
        if self.trivial:
            return ()
        return tuple(self.original_ids[i] for i in M)


def reduce_graph(n, edges, r):
    """Accept an arbitrary red-blue multigraph, with vertices 0..n-1."""
    n, r = index(n), index(r)
    if n < 0:
        raise ValueError("negative vertex count")
    E, ids, used = [], [], set()
    for i, row in enumerate(edges):
        u, v, c = map(index, row)
        if not (0 <= u < n and 0 <= v < n and c in (0, 1)):
            raise ValueError("bad edge")
        if u != v:
            E.append((u, v, c))
            ids.append(i)
            used.update((u, v))
    if n == 0 or n % 2 or n != len(used) or r < 0 or r > n//2:
        target = int(n != 0 or r != 0)
        return Reduction(build(2, [(0, 1, 0)], target), (), True)
    return Reduction(build(n, E, r), tuple(ids), False)
