"""Exact red count on a ring with blue chords of one common offset.

Vertices are L_i=2*i and R_i=2*i+1. Ring edges L_i R_i are blue and
R_i L_{i+1} are red (indices modulo N). Any other blue chord is allowed,
but the running time is exponential in the number of distinct chords
outside the prescribed offset. Run this file directly for small-graph tests.
"""


def _prefix_counts(N, d, k, q, h, allowed):
    """Find prefix counts z by integral difference constraints."""
    arcs = []

    def bound(a, b, low, high):
        # low <= z[b] - z[a] <= high
        arcs.extend(((a, b, high), (b, a, -low)))

    bound(0, N, k, k)
    for i in range(N):
        bound(i, i+1, 0, int(i in allowed))
        # Immediately after L_i the last d+1 starts cover the position.
        # After R_i only d of them do. A wrapped window includes one k.
        for j, width in ((2*i, d+1), (2*i+1, d)):
            start = i+1-width
            low = q-h[j]
            if start < 0:
                start += N
                low -= k
            bound(start, i+1, low, low+1)

    # Bellman-Ford from a zero-cost auxiliary source to all prefix positions.
    z = [0]*(N+1)
    for _ in range(N+1):
        changed = False
        for u, v, cost in arcs:
            if z[v] > z[u]+cost:
                z[v] = z[u]+cost
                changed = True
        if not changed:
            return [v-z[0] for v in z]
    return None


def find_chords(N, chords, r, d):
    """Return the selected blue chord pairs (input orientations), or None.

    The empty list at r=0 or N means that a ring matching suffices. The
    usual input has disjoint chords. Shared endpoints and duplicate blue
    pairs are accepted too. An extra copy of a ring edge is treated as blue.

    Let a count the exceptional chords. After preprocessing the search takes
    O(2**a * N**3) arithmetic operations, polynomial for a=O(log N).
    """
    if not all(isinstance(t, int) for t in (N, r, d)) or N < 0:
        raise ValueError("expected integer N >= 0, target and offset")
    unique = {}
    for u, v in chords:
        if not (isinstance(u, int) and isinstance(v, int)
                and 0 <= u < 2*N and 0 <= v < 2*N and u != v):
            raise ValueError("invalid chord endpoints")
        unique.setdefault((min(u, v), max(u, v)), (u, v))
    if not 0 <= r <= N:
        return None
    if r in (0, N):
        return []

    d %= N
    regular, exceptions = {}, []
    for u, v in unique.values():
        left, right = (v, u) if u % 2 else (u, v)
        if left % 2 == 0 and right % 2 == 1 and (right//2-left//2) % N == d:
            regular[left//2] = (u, v)
        else:
            exceptions.append((u, v))

    for mask in range(1 << len(exceptions)):
        selected = [e for i, e in enumerate(exceptions) if mask >> i & 1]
        if len(selected) > N-r:
            continue
        used = {v for e in selected for v in e}
        if len(used) != 2*len(selected):
            continue
        h, height = [], 0
        for j in range(2*N):
            if j in used:
                height += 1 if j % 2 == 0 else -1
            h.append(height)
        if height:
            continue
        allowed = {i for i, (u, v) in regular.items() if u not in used and v not in used}
        offset = sum(h[1::2])
        for k in range(min(len(allowed), N-r-len(selected))+1):
            # y_j = h_j + regular coverage at j - q must be 0 or 1.
            # Each regular chord covers exactly d odd positions.
            q, rem = divmod(offset+k*d-r, N)
            if rem:
                continue
            if len(allowed) == N:
                # Balanced starts make every cyclic window sum a rounding
                # of its average. Here all exception choices are empty.
                z = [i*k//N for i in range(N+1)]
            else:
                z = _prefix_counts(N, d, k, q, h, allowed)
            if z is not None:
                return selected+[regular[i] for i in range(N) if z[i+1] > z[i]]
    return None


def _red_counts(N, chords, require_all=False):
    """Independent matching enumeration. No prefix or window logic."""
    if require_all:
        endpoints = {u for e in chords for u in e}
        if len(endpoints) != 2*len(chords):
            return set()
    else:
        endpoints = set()
    adj = [[] for _ in range(2*N)]

    def edge(u, v, c):
        adj[u].append((v, c))
        adj[v].append((u, c))

    for i in range(N):
        edge(2*i, 2*i+1, 0)
        edge(2*i+1, (2*i+2) % (2*N), 1)
    if not require_all:
        for u, v in chords:
            edge(u, v, 0)

    def visit(left):
        if not left:
            return {0}
        u = min(left)
        return {c+x for v, c in adj[u] if v in left for x in visit(left-{u, v})}

    return visit(set(range(2*N))-endpoints)


def _check(N, chords, offsets):
    expected = _red_counts(N, chords)
    count = 0
    for d in offsets:
        for r in range(N+1):
            got = find_chords(N, chords, r, d)
            assert (got is not None) == (r in expected), (N, chords, r, d, got, expected)
            if got is not None:
                assert all(e in chords for e in got)
                assert r in _red_counts(N, got, True), (N, chords, r, d, got)
            count += 1
    return count


def _disjoint(N, left):
    if not left:
        yield []
        return
    u = min(left)
    yield from _disjoint(N, left-{u})
    for v in sorted(left-{u}):
        if (v-u) % (2*N) not in (1, 2*N-1):
            for rest in _disjoint(N, left-{u, v}):
                yield [(u, v)]+rest


if __name__ == "__main__":
    from random import Random

    assert find_chords(0, [], 0, 0) == []
    assert find_chords(3, [], -1, 1) is None
    assert find_chords(3, [], 4, 1) is None
    tests = graphs = 0
    for n in range(1, 6):
        for chords in _disjoint(n, set(range(2*n))):
            graphs += 1
            tests += _check(n, chords, range(n))
    print("disjoint chord sets:", graphs, "targets and offsets:", tests)

    rng = Random(317)
    tests = 0
    for _ in range(300):
        n = rng.randrange(2, 11)
        d = rng.randrange(n)
        chords = [(2*((i+d) % n)+1, 2*i) for i in range(n) if rng.randrange(3)]
        chords += [tuple(rng.sample(range(2*n), 2)) for _ in range(rng.randrange(7))]
        tests += _check(n, chords, (d, d-n))
    print("shared endpoints, repeated edges and mixed offsets:", tests)
