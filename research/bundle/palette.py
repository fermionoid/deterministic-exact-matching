"""Integer Pfaffian probes for the small-alphabet result in palette.md.

No rank condition. Nonzero proves existence. Exhaustion of a sampled
list does not prove absence. Vertices and physical edge IDs start at 0.
Only the Python standard library is needed.
"""

def alphabet(size):
    """A set whose nonidentity affine copies of nonzero slope meet it at most twice."""
    if not isinstance(size, int) or size < 1:
        raise ValueError("size must be a positive integer")
    base = 2 * size * size + 1
    return tuple(i + base*i*i for i in range(1, size+1))


def _input(n, edges):
    if not isinstance(n, int) or n < 0:
        raise ValueError("expected a nonnegative graph order")
    clean = []
    for u, v, c in edges:
        if (not all(isinstance(i, int) for i in (u, v, c))
                or not 0 <= u < n or not 0 <= v < n or u == v or c not in (0, 1)):
            raise ValueError("expected loopless edges (u,v,red_bit)")
        clean.append((min(u, v), max(u, v), c))
    return clean


def draw_table(n, size, rng, split=True):
    """One assignment on all unordered pairs, before seeing an input.

    With split=False, both colours share each value (simple graphs only).
    Otherwise use disjoint palettes, each of the specified size. Equally
    coloured parallel copies always share a value.
    """
    values = alphabet(2*size if split else size)
    out = {}
    for i in range(n):
        for j in range(i+1, n):
            blue = values[rng.randrange(size)]
            red = values[size + rng.randrange(size)] if split else blue
            out[i,j,0], out[i,j,1] = blue, red
    return out


def _pf(a):
    """Fraction-free skew elimination with simultaneous row and column swaps."""
    n = len(a)
    sign = previous = 1
    for i in range(0, n, 2):
        j = i + 1
        if not a[i][j]:
            q = next((v for v in range(j+1, n) if a[i][v]), None)
            if q is None:
                return 0
            a[j], a[q] = a[q], a[j]
            for row in a:
                row[j], row[q] = row[q], row[j]
            sign = -sign
        pivot = a[i][j]
        for u in range(j+1, n):
            for v in range(u+1, n):
                x = pivot*a[u][v] - a[i][u]*a[j][v] + a[i][v]*a[j][u]
                x, rem = divmod(x, previous)
                if rem:
                    raise ArithmeticError("inexact skew update")
                a[u][v], a[v][u] = x, -x
        previous = pivot
    return sign*previous


def _value(vertices, es, w, target, first=None):
    n = len(vertices)
    if n%2 or target < 0 or target > n//2:
        return 0
    if not n:
        return 1
    if n > 2*len(es):
        return 0
    # A coefficient has absolute value at most (m*max|w|)^(n/2).
    width = 2 + (n//2)*(len(es)*max(map(abs,w))).bit_length()
    place = {v:i for i,v in enumerate(vertices)}
    mat = [[0]*n for _ in range(n)]
    for e, (u,v,c) in enumerate(es):
        i,j = place.get(u), place.get(v)
        if i is None or j is None or (i == 0 and first is not None and e not in first):
            continue
        weight = w[e] << (width*c)
        mat[i][j] += weight
        mat[j][i] -= weight
    val = _pf(mat)
    # Round away the lower places, then take a centred residue.
    shift = width*target
    z = (val + ((1 << (shift-1)) if shift else 0)) >> shift
    half = 1 << (width-1)
    return (z + half) % (2*half) - half


def _weights(es, weights):
    w = tuple(weights)
    if len(w) != len(es) or any(not isinstance(x,int) for x in w):
        raise ValueError("one integer multiplier per indexed edge")
    return w


def coefficient(n, edges, weights, target):
    """Return the signed coefficient, including zero if there is cancellation."""
    es = _input(n, edges)
    w = _weights(es, weights)
    if not isinstance(target, int):
        raise ValueError("integer target required")
    if n > 2*len(es):
        return 0
    return _value(list(range(n)), es, w, target)


def probe(n, edges, weights, target):
    """Test one assignment, extracting a matching if the coefficient is nonzero."""
    es = _input(n, edges)
    w = _weights(es, weights)
    value = coefficient(n, es, w, target)
    if not value:
        return dict(answer='unknown', value=0)
    chosen = []
    left, r = list(range(n)), target
    while left:
        options = [e for e,(u,v,_) in enumerate(es) if u==left[0] and v in left and w[e]]
        if not options:
            raise ArithmeticError("empty expansion of a nonzero coefficient")
        while len(options)>1:
            k = len(options)//2
            if _value(left,es,w,r,set(options[:k])):
                options = options[:k]
            else:
                options = options[k:]
        e = options[0]
        u,v,c = es[e]
        chosen.append(e)
        left = [x for x in left if x!=u and x!=v]
        r -= c
    if r or sorted(x for e in chosen for x in es[e][:2]) != list(range(n)):
        raise ArithmeticError("invalid witness")
    return dict(answer='yes', matching=sorted(chosen), value=value)
