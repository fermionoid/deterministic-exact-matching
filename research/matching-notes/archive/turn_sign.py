"""Exact signed filters for a double word. Letters are hashable.
The reference is a subset of letters, independent of orientation.
Coefficients are exact Gaussian integers a + i*b, returned as (a,b).
"""
from operator import index
from exterior_red import _sign


def orbit(word):
    """Return triples (F-entry, F-exit, following letter) in cyclic order."""
    if len(word) % 2 or not word:
        raise ValueError("nonempty even length required")
    at = {}
    for j, label in enumerate(word):
        at.setdefault(label, []).append(j)
    if any(len(a) != 2 for a in at.values()):
        raise ValueError("a double word is required")
    d = []
    i = 0
    while True:
        j = i ^ 1
        d.append((i, j, word[j]))
        i = sum(at[word[j]])-j
        if i == 0:
            break
    if 2*len(d) != len(word):
        raise ValueError("more than one orbit")
    return d


def _add(a, b, sign=1):
    for q, v in b.items():
        x = a.get(q, 0) + sign*v
        if x:
            a[q] = x
        else:
            a.pop(q, None)


def _madd(a, b, c, limit):
    """Accumulate a product. An index is (blue count, wedge mask, imaginary bit)."""
    for (x, s, u), value in b.items():
        for (y, t, v), cost in c.items():
            if x+y > limit or s & t:
                continue
            k = (x+y, s | t, u ^ v)
            z = a.get(k, 0) + value*cost*_sign(s, t)*(1-2*(u & v))
            if z:
                a[k] = z
            else:
                a.pop(k, None)


def _times(a, b, limit):
    c = {}
    _madd(c, a, b, limit)
    return c


def _phase(count=0, exp=0):
    return {(count, 0, exp & 1): 1-(exp & 2)}


def _pf(n, entries, limit):
    m = n//2
    t = [{} for j in range(n)]
    for i, j, w in entries:
        _add(t[i ^ 1].setdefault(j, {}), w, 1 if i & 1 else -1)
        _add(t[j ^ 1].setdefault(i, {}), w, -1 if j & 1 else 1)
    a = t
    traces, p = [None], [_phase()]
    for d in range(1, m+1):
        tr = {}
        for i in range(n):
            _add(tr, a[i].get(i, {}))
        traces.append(tr)
        val = {}
        for j in range(1, d+1):
            _madd(val, p[d-j], traces[j], limit)
        assert all(v % (2*d) == 0 for v in val.values())
        p.append({k: v//(-2*d) for k, v in val.items()})
        if d == m:
            break
        nxt = [{} for j in range(n)]
        for i, row in enumerate(a):
            for j, w in row.items():
                if w:
                    for k, cost in t[j].items():
                        if cost:
                            _madd(nxt[i].setdefault(k, {}), w, cost, limit)
        a = nxt
    return p[-1]


def _setup(word, ref, r):
    d = orbit(word)
    m = len(d)
    if r < 0 or r % 2 or r > m or not ref <= set(word):
        raise ValueError("invalid reference or exterior degree")
    y = [int(a in ref) for _, _, a in d]
    pairs = [tuple(sorted((d[i][1], d[(i+1) % m][0]))) for i in range(m)]
    polar = [0]*m
    common = 0
    for i, (a, b) in enumerate(pairs):
        for j in range(i):
            u, v = pairs[j]
            if a < u < b < v or u < a < v < b:
                common += 2*y[i]*y[j]
                polar[i] += 2*y[j]
                polar[j] += 2*y[i]
    phase = []
    forms = []
    for i, (a, b, _) in enumerate(d):
        f = int(a > b)
        c, w = i+1, a//2+1
        u, v, _ = d[(i+1) % m]
        flip = int(u > v)
        # Crossing the chosen cut reverses the C-order of this blue edge.
        p = int((b > u) != (i == m-1))
        q = 2*p+f+flip
        common += q*y[i]
        phase.append(polar[i]+q*(1-2*y[i]))
        forms.append({(0, (1 << j) | (1 << (r+k)), f):
                      (1-2*f)*c**j*w**k for j in range(r) for k in range(r)})

    def unit(i, diff):
        ans = _phase()
        if diff:
            _add(ans, forms[i], diff)
        return ans

    prefix = _phase(0, common)
    edges = []
    for i, (a, b) in enumerate(pairs):
        prefix = _times(prefix, unit(i, y[i]-y[i-1]), 0)
        w = _times(_phase(1, phase[i]), unit(i, 1-2*y[i]), 1)
        w = _times(w, unit((i+1) % m, 2*y[i]-1), 1)
        edges.append((a, b, w))
    for j in range(len(word)-1):
        edges.append((j, j+1, _phase()))
    return d, prefix, edges


def _extract(orders, prefix, edges, limit, r):
    p = _times(prefix, _pf(orders, edges, limit), limit)
    top = (1 << (2*r))-1
    return [(p.get((j, top, 0), 0), p.get((j, top, 1), 0))
            for j in range(limit+1)]


def spectrum(word, r, reference=()):
    """A row of exact coefficients indexed by retained count."""
    _, prefix, edges = _setup(word, set(reference), index(r))
    return _extract(len(word), prefix, edges, len(word)//2, index(r))


def find(word, target, bound=None, reference=()):
    """Return a frozenset of retained letters, or None if all tested sums vanish.
    None implies NO only with a valid bound on *all* target solutions.
    Without a bound, use the unconditional (exponential) bound m.
    """
    m, t = len(word)//2, index(target)
    if not 0 <= t <= m:
        raise ValueError("target outside range")
    bound = m if bound is None else index(bound)
    if bound < 0:
        raise ValueError("negative bound")
    ref = set(reference)
    for r in range(0, min(m, bound)+1, 2):
        d, prefix, edges = _setup(word, ref, r)

        def test(sub):
            return _extract(len(word), prefix, sub, t, r)[t] != (0, 0)

        if not test(edges):
            continue
        kept = set()
        for i in range(m-1, -1, -1):
            smaller = edges[:i]+edges[i+1:]
            if test(smaller):
                edges = smaller
            else:
                kept.add(d[i][2])
                # Zero after forbidding may result from cancellation.
                # Force this blue edge by removing incident path edges.
                a, b, _ = edges[i]
                edges = edges[:i+1] + [e for e in edges[i+1:]
                                      if a not in e[:2] and b not in e[:2]]
        assert len(kept) == t
        return frozenset(kept)
    return None
