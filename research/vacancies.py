"""Perfect and two-exposed-vertex matchings at a prescribed red count.

Research draft · Awaiting independent review.
An unsuccessful search with a fixed degree is inconclusive.
"""
from collections import defaultdict, deque


def indices(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x -= bit


def feature(x, m, degree):
    """One bit for the empty monomial, then edge bits and optionally pairs."""
    if degree == 0:
        return 1
    v = x | (1 << m)
    if degree == 1:
        return v
    if degree != 2:
        raise ValueError("supported degrees are 0, 1 and 2")
    for i in indices(x):
        v |= (x & ((1 << i) - 1)) << (m + 1 + i * (i - 1) // 2)
    return v


def insert(rows, v):
    while v:
        p = v.bit_length()
        w = rows.get(p)
        if w is None:
            rows[p] = v
            return True
        v ^= w
    return False


def key(n, edges, x):
    if x < 0 or x >> len(edges):
        raise ValueError("invalid mask")
    unmatched = (1 << n) - 1
    cost = 0
    for i in indices(x):
        u, v, c = edges[i]
        mark = (1 << u) | (1 << v)
        if u == v or unmatched & mark != mark:
            raise ValueError("invalid matching")
        unmatched ^= mark
        cost += c
    return unmatched, cost


def explore(n, edges, initial, degree=1, *, all_rows=False, roots=None, mono=False):
    """Keep a basis over GF(2) of the generated feature vectors in each state."""
    m = len(edges)
    adj = [[] for _ in range(n)]
    incidence = [0] * n
    ends = []
    cost = []
    for i, (u, v, c) in enumerate(edges):
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("bad edge")
        if not isinstance(c, int):
            raise ValueError("expected integer weights")
        adj[u].append((v, 1 << i, c))
        adj[v].append((u, 1 << i, c))
        incidence[u] |= 1 << i
        incidence[v] |= 1 << i
        ends.append((1 << u) | (1 << v))
        cost.append(c)
    queue = deque()
    table = defaultdict(dict)
    answer = {}
    retained = defaultdict(list) if all_rows else None

    def put(D, t, x):
        k = D, t
        if insert(table[k], feature(x, m, degree)):
            if not D:
                answer.setdefault(t, x)
            if retained is not None:
                retained[k].append(x)
            queue.append((D, t, x))

    D, t = key(n, edges, initial)
    if D:
        raise ValueError("expected an initial perfect matching")
    put(0, t, initial)
    if roots:
        for x in roots:
            put(*key(n, edges, x), x)
    while queue:
        D, t, x = queue.popleft()
        if D == 0:
            for i in indices(x):
                if mono and not (initial >> i & 1):
                    continue
                put(ends[i], t - cost[i], x ^ (1 << i))
            continue
        for u in indices(D):
            for v, mark, c in adj[u]:
                if mono and initial & mark:
                    continue
                if D >> v & 1:
                    if u < v:
                        put(0, t + c, x | mark)
                else:
                    gone = x & incidence[v]
                    if mono and not (initial & gone):
                        continue
                    j = gone.bit_length() - 1
                    nxt = D ^ (1 << u) ^ (1 << v) ^ ends[j]
                    put(nxt, t + c - cost[j], x ^ mark ^ gone)
    return answer, table, retained
