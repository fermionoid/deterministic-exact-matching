"""Find a cut from a two-root matching search. All dual input is doubled.

The implementation checks more candidate cuts than the proof requires.
Every (S, bound, kind) returned controls |M' intersect delta(S)| for
every perfect matching M'. Sizes, vertex labels and arithmetic are exact.
"""
def _components(V, Z):
    """Children in descending order of cardinality, followed by singletons."""
    top = frozenset(V)
    assert top not in Z
    kids = {top: []}
    for B in sorted(Z, key=lambda s: (-len(s), tuple(sorted(s)))):
        assert len(B) >= 3 and len(B) % 2 and B <= top
        parent = top
        while True:
            nxt = next((C for C in kids[parent] if B <= C), None)
            if nxt is None:
                break
            parent = nxt
        assert not any(B & C for C in kids[parent])
        kids[parent].append(B)
        kids[B] = []
    for B in kids:
        missing = B.difference(*kids[B])
        kids[B].extend(frozenset([v]) for v in sorted(missing))
    return kids


def _threshold_sets(V, y, Z, spine):
    """Point-price minus one, spine coordinates, depth, and activation data."""
    top = frozenset(V)
    kids = _components(top, Z)
    floor = {}
    for B in reversed(list(kids)):
        for C in kids[B]:
            if len(C) == 1:
                floor[C] = y[next(iter(C))] - 1
        floor[B] = Z.get(B, 0) + min(floor[C] for C in kids[B])
    x = {top: 0}
    depth = {top: 0}
    data = []
    breaks = set()
    # R = maximum ancestor radius causing a wholesale positive contraction.
    R = {top: 0}
    for B in kids:
        for C in kids[B]:
            if C in spine:
                assert B == top or B in spine
                x[C] = x[B] + Z[C]
                depth[C] = R[C] = 0
                continue
            x[C] = x[B]
            depth[C] = depth[B] + Z.get(C, 0)
            # If an ancestor has already swallowed C it contributes no token.
            neg = -floor[C]-depth[B] if len(C)==1 else 0
            pos = floor[C]-depth[B]
            R[C] = max(R[B], pos)
            if len(C)==1:
                R[C] = max(R[C], neg)
            breaks.update((x[C], x[C]-R[C], x[C]+R[C]))
            data.append((C, x[C], R[B], pos, neg))
    return data, sorted(breaks)


def spine_cuts(n, y, Z, spine):
    """Group all active points together. The inactive points split at t."""
    data, grid = _threshold_sets(range(n), y, Z, spine)
    for a,b in zip(grid, grid[1:]):
        t = a+b   # Twice the coordinate in the doubled metric.
        left, right = set(), set()
        balance = 0
        for C, x, parent, pos, neg in data:
            d = abs(2*x-t)
            if d < 2*parent:
                continue
            if d < 2*pos:
                balance -= 1
            elif len(C)==1:
                if d < 2*neg:
                    balance += 1
                else:
                    (left if 2*x < t else right).update(C)
        assert balance >= 0
        for S in (left, right, left | right):
            if S and len(S)<n:
                yield frozenset(S), balance, "chain"


def point_cuts(n, y, Z, h):
    """Contract the maximal small blossoms, discard prices above them."""
    top = frozenset(range(n))
    kids = _components(top, {B: z for B,z in Z.items() if len(B) <= h})
    floor = {}
    for B in reversed(list(kids)):
        for C in kids[B]:
            if len(C) == 1:
                floor[C] = y[next(iter(C))] - 1
        floor[B] = Z.get(B, 0) + min(floor[C] for C in kids[B])
    nodes = kids[top]
    # A non-singleton has to be above -t for this pass.
    t0 = max([0]+[-floor[C] for C in nodes if len(C)>1])
    vals = sorted({t0} | {abs(floor[C]) for C in nodes if abs(floor[C])>t0})
    for a,b in zip(vals,vals[1:]):
        S, balance = set(), 0
        for C in nodes:
            if abs(2*floor[C]) > a+b:
                S.update(C)
                balance += 1 if floor[C]<0 else -1
        assert balance>=0
        if S and len(S)<n:
            yield frozenset(S), balance, "point"


def candidates(n, y, z, L):
    """Extended candidate list also useful on small test instances."""
    Z = {frozenset(B): p for B,p in z.items() if p>0}
    h = max(1,L//100)
    medium = {B for B in Z if h<=len(B)<=n-h}
    spine = max(({B for B in medium if v in B} for v in range(n)),
                key=lambda C:sum(Z[B] for B in C))
    if spine:
        low = min(spine, key=len)
        spine = {B for B in Z if low <= B}
        yield from spine_cuts(n,y,Z,spine)
    yield from spine_cuts(n,y,Z,set())
    yield from point_cuts(n,y,Z,h)
    if h<3:
        yield from point_cuts(n,y,Z,3)
    # Direct odd-cut bound from the slack of any perfect matching.
    for B,p in Z.items():
        yield B, 1+(n-2*L)//p, "odd"
    yield frozenset(range((h+1)//2)), (h+1)//2, "small"


def choose(n, y, z, L):
    need = max(1,L//200)
    return min((entry for entry in candidates(n,y,z,L)
                if need<=len(entry[0])<=n-need),
               key=lambda e:(e[1], abs(2*len(e[0])-n)))
