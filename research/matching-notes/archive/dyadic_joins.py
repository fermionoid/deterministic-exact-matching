"""Exact residue of a weighted T-join modulo a power of two. Python 3.10+.

Physical edge i is bit i. Vertex numbers are zero based. All arithmetic is
integer, including the linear algebra over F_2. See dyadic_joins.md.
"""
from collections import Counter


def bits(a):
    while a:
        k = a & -a
        yield k.bit_length() - 1
        a ^= k


def nullspace_rows(rows, n):
    """Bit basis of the orthogonal complement of the input rows in F2^n."""
    pivots = {}
    for a in rows:
        while a:
            p = a.bit_length() - 1
            if p not in pivots:
                pivots[p] = a
                break
            a ^= pivots[p]
    columns = [1 << i for i in range(n) if i not in pivots]
    for p in sorted(pivots):
        for j, v in enumerate(columns):
            if (v & pivots[p]).bit_count() & 1:
                columns[j] |= 1 << p
    return columns


def condition(offset, basis, mask, bit):
    """Intersect an affine space with dot(mask, x) = bit. None if empty."""
    pivot = next((b for b in basis if (mask & b).bit_count() & 1), 0)
    if ((mask & offset).bit_count() ^ bit) & 1:
        if not pivot:
            return None
        offset ^= pivot
    if not pivot:
        return offset, basis
    return offset, tuple(b ^ pivot if (mask & b).bit_count() & 1 else b
                         for b in basis if b != pivot)


def graph_space(n, endpoints, target):
    if n < 0 or target < 0 or target >> n:
        raise ValueError("invalid vertex mask")
    incidence = [0] * n
    for j, (u, v) in enumerate(endpoints):
        if not 0 <= u < n or not 0 <= v < n:
            raise ValueError("unknown endpoint")
        incidence[u] ^= 1 << j
        incidence[v] ^= 1 << j
    space = 0, tuple(1 << j for j in range(len(endpoints)))
    for i, mask in enumerate(incidence):
        space = condition(*space, mask, (target >> i) & 1)
        if space is None:
            return None
    return space


def forms(basis, m):
    cols = [0] * m
    for i, b in enumerate(basis):
        for e in bits(b):
            cols[e] |= 1 << i
    return cols


def combine(offset, basis, cost, rem, q):
    """Coefficients again refer to physical bits, never complemented bits."""
    groups = {}
    result = [0] * len(cost)
    for j, col in enumerate(forms(basis, len(cost))):
        if not col:
            rem -= cost[j] * ((offset >> j) & 1)
            continue
        h = groups.setdefault(col, j)
        if ((offset >> j) ^ (offset >> h)) & 1:
            rem -= cost[j]
            result[h] -= cost[j]
        else:
            result[h] += cost[j]
    return tuple(w % q for w in result), rem % q


def symplectic_frame(basis, odd, limit):
    """Select pairs for the alternating form on a parity kernel."""
    pool, chosen = list(basis), []
    while pool and len(chosen) < limit:
        a = pool.pop()
        b = next((v for v in pool if (v & odd & a).bit_count() & 1), 0)
        if not b:
            continue
        pool.remove(b)
        chosen.extend((a, b))
        for j, v in enumerate(pool):
            pool[j] = (v ^ (b if (v & odd & a).bit_count() & 1 else 0)
                         ^ (a if (v & odd & b).bit_count() & 1 else 0))
    return chosen


def small_cycle(basis, keep):
    """Return a loop or a parallel pair in the projected graphic code."""
    positions = list(bits(keep))
    # A projection of a basis generates the projected code. A weight-1
    # or weight-2 word is recognized by the dual parity check columns.
    projected = [sum(1 << j for j, p in enumerate(positions) if (b >> p) & 1)
                 for b in basis]
    cols = forms(nullspace_rows(projected, len(positions)), len(positions))
    seen = {}
    for p, v in zip(positions, cols):
        if not v:
            return 1 << p
        if v in seen:
            return (1 << p) | (1 << seen[v])
        seen[v] = p
    return 0


def words(offset, basis):
    x = offset
    yield x
    for i in range(1, 1 << len(basis)):
        x ^= basis[(i & -i).bit_length() - 1]
        yield x


def compact_graph(n, edges, target):
    """Remove isolated vertices without an array indexed by the largest ID."""
    from operator import index
    n, target = index(n), index(target)
    if n < 0 or target < 0 or target.bit_length() > n:
        raise ValueError("invalid vertex mask")
    labels, out = {}, []
    for u, v, w in edges:
        u, v = index(u), index(v)
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError("unknown endpoint")
        out.append((labels.setdefault(u,len(labels)),
                    labels.setdefault(v,len(labels)),index(w)))
    compact=0
    for v in bits(target):
        if v not in labels:
            return None
        compact |= 1 << labels[v]
    return len(labels),tuple(out),compact


def solve(n, edges, target, rem, q, stats=None):
    """Return a physical-edge mask or None. target is a vertex mask."""
    if q <= 0 or q & (q - 1):
        raise ValueError("q must be a positive power of two")
    compact = compact_graph(n, edges, target)
    if compact is None:
        return None
    n, edges, target = compact
    total = tuple(w for u, v, w in edges)
    space = graph_space(n, [(u, v) for u, v, w in edges], target)
    if space is None:
        return None
    stats = Counter() if stats is None else stats

    def inc(key):
        stats[key] = stats.get(key, 0) + 1

    def visit(off, basis, cost, t, mod):
        # Yield child states. StopIteration.value is a witness or None.
        inc("nodes")
        if mod == 1:
            return off
        cost, t = combine(off, basis, cost, t, mod)
        odd = sum(1 << i for i, w in enumerate(cost) if w & 1)
        parity = condition(off, basis, odd, t & 1)
        if parity is None:
            inc("no_parity")
            return None
        if not any(cost):
            return off if t == 0 else None
        if mod == 2:
            return parity[0]
        frame = symplectic_frame(parity[1], odd, mod - 2)
        if len(frame) == mod - 2:
            inc("high")
            if mod >= 32:
                from dyadic_witness import high_witness
                # The only constraints added before this high-rank leaf
                # were pins of individual physical edges. All other fixed
                # coordinates are forced. combine already removed their cost.
                free = 0
                for b in basis:
                    free |= b
                ids = list(bits(free))
                pool = [(edges[i][0], edges[i][1], cost[i]) for i in ids]
                remaining = 0
                for i in bits(off & free):
                    u, v, _ = edges[i]
                    remaining ^= (1 << u) ^ (1 << v)
                sub = high_witness(n, pool, remaining, t, mod)
                if sub is None:
                    raise AssertionError("rank dropped after removing constants")
                inc("high_poly")
                return (off & ~free) | sum(1 << ids[j] for j in bits(sub))
            for x in words(parity[0], frame):
                if sum(cost[i] for i in bits(x)) % mod == t:
                    return x
            raise AssertionError("high rank failed")
        small = small_cycle(basis, odd)
        inc(("loop" if small.bit_count() == 1 else "pair") if small else "simple")
        # Split the basis along projection onto the chosen physical bits.
        # Each projected value gets exactly one offset.
        split, fixed = [], basis
        for i in bits(small or odd):
            pivot = next((v for v in fixed if v & (1 << i)), 0)
            if pivot:
                split.append(pivot)
                fixed = condition(0, fixed, 1 << i, 0)[1]
        for x in words(off, split):
            if small:
                yield x, fixed, cost, t, mod
            else:
                cc, tt = combine(x, fixed, cost, t, mod)
                assert not any(w & 1 for w in cc)
                if tt & 1:
                    continue
                yield x, fixed, tuple(w // 2 for w in cc), tt // 2, mod // 2
        return None

    # One suspended iterator per depth. No recursion and no materialization
    # of all assignments in a branch.
    answer = None
    stack = [visit(*space, total, rem, q)]
    while stack:
        try:
            state = next(stack[-1])
        except StopIteration as result:
            stack.pop()
            if result.value is not None:
                answer = result.value
                break
        else:
            stack.append(visit(*state))
    if answer is not None:
        actual = 0
        for i in bits(answer):
            u, v, w = edges[i]
            actual ^= (1 << u) ^ (1 << v)
        if actual != target or (sum(total[i] for i in bits(answer)) - rem) % q:
            raise AssertionError("bad witness")
    return answer
