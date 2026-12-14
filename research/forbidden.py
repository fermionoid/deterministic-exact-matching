"""Avoiding forbidden sums on bipartite perfect matchings (standard library).

vertices numbered 0..n-1 on either side, edges (row, column, integer_label).
Both feasible() and witness() are deterministic. For t forbidden sums they
are polynomial for fixed t with any modulus, conditional on the research
proofs in the notes. Also polynomial for Sidon sets of any size.
Default residual solver uses the fixed-group algorithm. Set fallback=False
to expose the reduced instance or True for subset DP. See forbidden.md.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, lcm
from fixed_group import Group
import mod3
import mod4
import sidon


class ResidualCase(Exception):
    """A smaller instance, if explicitly requested instead of solving it."""

    def __init__(self, n, edges, modulus, forbidden):
        super().__init__(f"residual problem at order {modulus}, forbidden {sorted(forbidden)}")
        self.n, self.edges = n, tuple(edges)
        self.modulus, self.forbidden = modulus, frozenset(forbidden)


def _height(b, m):
    """Find a nonconstant integer-valued Freiman 3-homomorphism if one exists."""
    t = len(b)
    first = {}
    pivots = {}
    for trip in combinations_with_replacement(range(t), 3):
        key = sum(b[i] for i in trip) % m
        if key not in first:
            first[key] = trip
            continue
        row = [Fraction(trip.count(i)-first[key].count(i)) for i in range(1, t)]
        for i in sorted(pivots):
            if row[i]:
                row = [x-row[i]*y for x, y in zip(row, pivots[i])]
        if any(row):
            i = next(i for i, c in enumerate(row) if c)
            pivots[i] = [x/row[i] for x in row]
            if len(pivots) == t-1:
                return None
    x = [Fraction(0)]*(t-1)
    x[next(i for i in range(t-1) if i not in pivots)] = Fraction(1)
    for i in sorted(pivots, reverse=True):
        x[i] = -sum(a*y for a, y in zip(pivots[i], x))
    scale = lcm(*(v.denominator for v in x))
    return dict(zip(b, [0]+[int(v*scale) for v in x]))


def _support(n, edges):
    """A reference matching, total weight and exactly the usable edges."""
    g = {(i, j): w for i, j, w in edges}
    p = mod3._matching(n, g)
    if p is None:
        return None
    comp = mod3._components(mod3._directed(n, g, p))
    group = {i: t for t, C in enumerate(comp) for i in C}
    inv = {j: i for i, j in enumerate(p)}
    base = [g[i, p[i]] for i in range(n)]
    used = [(i, j, w) for i, j, w in edges if group[i] == group[inv[j]]]
    return inv, base, used, comp


def _lift(n, data, m, encode):
    """Return (offset, augmented edges), or None on an out-of-set sample.

    encode maps a residue to an integer or to None outside the test set.
    Each augmented edge has the original label and an auxiliary integer cost.
    """
    inv, base, edges, comp = data
    ref = sum(base) % m
    origin = encode(ref)
    if origin is None:
        return None
    out = [[] for _ in range(n)]
    back = [[] for _ in range(n)]
    for i, j, w in edges:
        k = inv[j]
        out[i].append((i, k, w-base[i]))
        back[k].append((i, k, w-base[i]))
    before, after = {}, {}
    for C in comp:
        r = C[0]
        before[r] = after[r] = []
        q = [r]
        for u in q:
            for a in out[u]:
                v = a[1]
                if v not in before:
                    before[v] = before[u]+[a]
                    q.append(v)
        q = [r]
        for v in q:
            for a in back[v]:
                u = a[0]
                if u not in after:
                    after[u] = [a]+after[v]
                    q.append(u)

    def score(walk):
        if not walk:
            return 0
        pos = {walk[0][0]: 0}
        stack = [walk[0][0]]
        total = [0]
        value = 0
        for i, j, w in walk:
            assert i == stack[-1]
            weight = total[-1]+w
            if j in pos:
                # Switch only this simple directed cycle at the reference.
                t = encode((ref+weight-total[pos[j]]) % m)
                if t is None:
                    return None
                value += t-origin
                while stack[-1] != j:
                    del pos[stack.pop()]
                    total.pop()
            else:
                pos[j] = len(stack)
                stack.append(j)
                total.append(weight)
        assert len(stack) == 1
        return value

    baseline = [score(before[i]+after[i]) for i in range(n)]
    if None in baseline:
        return None
    aug = []
    for i, j, w in edges:
        k = inv[j]
        h = score(before[i]+[(i, k, w-base[i])]+after[k])
        if h is None:
            return None
        aug.append((i, j, w, h-baseline[k]))
    return origin, aug


def _opt(n, edges):
    """Sparse Hungarian algorithm returning minimum and a dual, or None."""
    adj = [[] for _ in range(n+1)]
    for i, j, _, w in edges:
        adj[i+1].append((j+1, w))
    u, v, match = [0]*(n+1), [0]*(n+1), [0]*(n+1)
    for i in range(1, n+1):
        match[0] = i
        dist = [None]*(n+1)
        parent = [-1]*(n+1)
        seen = [False]*(n+1)
        j = 0
        while match[j]:
            seen[j] = True
            a = match[j]
            for b, w in adj[a]:
                if seen[b]:
                    continue
                cur = w-u[a]-v[b]
                if dist[b] is None or cur < dist[b]:
                    dist[b], parent[b] = cur, j
            delta, nxt = None, None
            for b in range(1, n+1):
                if seen[b] or dist[b] is None:
                    continue
                if delta is None or dist[b] < delta:
                    delta, nxt = dist[b], b
            if delta is None:
                return None
            for b in range(n+1):
                if seen[b]:
                    u[match[b]] += delta
                    v[b] -= delta
                elif dist[b] is not None:
                    dist[b] -= delta
            j = nxt
        while j:
            match[j] = match[parent[j]]
            j = parent[j]
    return -v[0], u[1:], v[1:]


def _remove(edges, i, j):
    return [(a-(a > i), b-(b > j), *rest)
            for a, b, *rest in edges if a != i and b != j]


def _subset(n, edges, m, b):
    adj = [[] for _ in range(n)]
    for i, j, w in edges:
        adj[i].append((j, w))
    states = {(0, 0)}
    for row in adj:
        states = {(mask | (1 << j), (h+w) % m)
                  for mask, h in states for j, w in row if not mask >> j & 1}
    return any(h not in b for _, h in states)

def _layers(n, aug, m, heights, offset, fallback):
    ans = _opt(n, aug)
    if ans is None:
        return False
    minimum, u, v = ans
    level = minimum + offset
    first = {a for a, h in heights.items() if h == level}
    if not first:
        return True
    tight = [(i, j, w) for i, j, w, h in aug if u[i]+v[j] == h]
    if _outside(n, tight, m, first, fallback):
        return True
    if len(tight) == len(aug):
        return False
    for i, j, w, h in aug:
        if u[i]+v[j] < h:
            remaining = {(a-w) % m: y for a, y in heights.items() if y > level}
            if _layers(n-1, _remove(aug, i, j), m, remaining, offset+h, fallback):
                return True
    return False


def _outside(n, edges, m, b, fallback):
    if len(b) == m:
        return False
    if not n:
        return 0 not in b
    data = _support(n, edges)
    if data is None:
        return False
    a = sum(data[1]) % m
    if a not in b:
        return True
    if len(b) == 1:
        return _lift(n, data, m, {a: 0}.get) is None
    if len(b) == 2:
        d = next(x-a for x in b if x != a)
        if 2*d % m == 0 or 3*d % m == 0:
            lift = _lift(n, data, m, {a: 0, (a+d) % m: 1}.get)
            if lift is None:
                return True
            if 2*d % m == 0:
                return False
            return 2 in mod3.residues(n, [(i, j, h) for i, j, _, h in lift[1]])

    if len(b) > 2 and sidon.is_sidon(b, m):
        return sidon.outside(data, m, b)
    height = _height(sorted(b), m)
    if height is not None:
        lift = _lift(n, data, m, height.get)
        if lift is None:
            return True
        offset, aug = lift
        return _layers(n, aug, m, height, offset, fallback)

    # The differences generate a small subgroup. Transfer all matching sums
    # to that subgroup via integer combinations of the sampled cycle labels.
    g = gcd(m, *(x-a for x in b))
    q = m//g
    assert q <= 3**(len(b)-1)
    lift = _lift(n, data, m, {x: ((x-a)//g) % q for x in b}.get)
    if lift is None:
        return True
    if q == len(b):
        return False
    small = [(i, j, h % q) for i, j, _, h in lift[1]]
    blocked = {((x-a)//g) % q for x in b}
    if q == 4 and len(b) == 3:
        target, = set(range(4)) - blocked
        return mod4.feasible(n, small, target)
    if q in (5, 6) and len(b) == 3:
        return sidon.outside(_support(n, small), q, blocked)
    if fallback == "group":
        if q > 2**n:
            # At fixed t, both q and 2**n are bounded constants on this branch.
            return _subset(n, small, q, blocked)
        group = Group((q,))
        values = group.witnesses(n, [(i, j, (h,)) for i, j, h in small])
        return any(x not in blocked for x, in values)
    if not fallback:
        raise ResidualCase(n, small, q, blocked)
    return _subset(n, small, q, blocked)


def _validate(n, edges, modulus):
    if n < 0 or modulus < 1:
        raise ValueError("part size must be nonnegative and modulus positive")
    edges = list(edges)
    if any(not (0 <= i < n and 0 <= j < n) for i, j, _ in edges):
        raise ValueError("invalid endpoint")
    return edges


def feasible(n, edges, modulus, forbidden, *, fallback="group"):
    """Does some perfect matching have label sum outside forbidden, mod modulus?"""
    edges = _validate(n, edges, modulus)
    return _outside(n, edges, modulus, {w % modulus for w in forbidden}, fallback)


def witness(n, edges, modulus, forbidden, *, fallback="group"):
    """An original-edge witness or None. Uses feasibility by self-reduction."""
    edges = _validate(n, edges, modulus)
    b = {w % modulus for w in forbidden}
    if not _outside(n, edges, modulus, b, fallback):
        return None
    remaining = list(range(n))
    solution = []
    for i in range(n):
        for a, j, w in edges:
            if a != i or j not in remaining:
                continue
            cols = {k: t for t, k in enumerate(c for c in remaining if c != j)}
            rest = [(u-i-1, cols[v], z) for u, v, z in edges if u > i and v in cols]
            new = {(h-w) % modulus for h in b}
            if _outside(n-i-1, rest, modulus, new, fallback):
                solution.append((a, j, w))
                remaining.remove(j)
                b = new
                break
        else:
            raise AssertionError("no feasible extension found")
    return solution


def outside_interval(n, edges, modulus, start, width):
    """Avoid {start, ..., start + width} mod modulus if 3*width < modulus."""
    edges = _validate(n, edges, modulus)
    if width < 0 or 3*width >= modulus:
        raise ValueError("requires 0 <= 3*width < modulus")
    data = _support(n, edges)
    if data is None:
        return False

    def encode(x):
        y = (x-start) % modulus
        return y if y <= width else None

    lift = _lift(n, data, modulus, encode)
    if lift is None:
        return True
    offset, aug = lift
    mn = offset+_opt(n, aug)[0]
    mx = offset-_opt(n, [(i, j, w, -h) for i, j, w, h in aug])[0]
    return mn < 0 or mx > width


if __name__ == "__main__":
    example = [(i, j, int(i == j)) for i in range(5) for j in range(5)]
    print(witness(5, example, 11, {0, 2, 5}))
