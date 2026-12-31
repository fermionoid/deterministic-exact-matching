"""Exact matching on an alternating ring using an endpoint sign formula.

Input positions and red counts follow chord_offsets.py. Set red_chords to
a common bit or one bit per chord. The number of probes is
at most 2**rank, where rank is the computed binary matrix rank. The method
does not promise a polynomial bound on all inputs.
"""
from itertools import combinations, product
from one_hit import probe


def _parity(x):
    return bin(x).count("1") % 2


def _basis(rows):
    pivots = {}
    for a in rows:
        while a:
            i = a.bit_length()-1
            if i not in pivots:
                pivots[i] = a
                break
            a ^= pivots[i]
    return pivots


def _completion(rows):
    # Grow a nonsingular submatrix with disjoint row/column indices.
    # Keep the Schur complement on still available indices.
    residual = list(rows)
    n = len(rows)
    alive = (1 << n)-1
    while True:
        entry = next(((i,row & alive & ~(1 << i)) for i,row in enumerate(residual)
                      if (alive >> i) & 1 and row & alive & ~(1 << i)), None)
        if entry is None:
            break
        i, available = entry
        bit = available & -available
        alive ^= (1 << i) | bit
        pivot = residual[i]
        for j in range(n):
            if (alive >> j) & 1 and residual[j] & bit:
                residual[j] ^= pivot
    mask = sum((1 << i) & r for i,r in enumerate(residual)) & alive
    nonisolated = sum(1 << i for i,r in enumerate(rows) if r)
    opts = (0,mask,(1 << n)-1,nonisolated)
    def score(d):
        rank = len(_basis(row ^ (d & (1 << i)) for i,row in enumerate(rows)))
        return rank, bin(d).count("1")
    return min(opts, key=score)


def _q(rows, x):
    return sum(_parity(x & row & ((1 << i)-1))
               for i,row in enumerate(rows) if (x >> i) & 1) % 2


def _signs(rows, diagonal):
    basis = _basis(row ^ (diagonal & (1 << i)) for i,row in enumerate(rows))
    linear = 0
    for j in range(len(rows)):
        if j in basis:
            continue
        # Kernel vector with nonpivot coordinates equal to the j-th unit.
        u = 1 << j
        for i,row in sorted(basis.items()):
            u |= _parity(u & row) << i
        count = bin(diagonal & u).count("1")
        assert count % 2 == 0
        linear |= ((_q(rows,u)+count//2) % 2) << j
    return tuple(basis.values()), linear


def matrices(chords):
    # Last coordinate is the wrap edge of the alternating ring.
    n = len(chords)
    cross, inv = [0]*(n+1), [0]*(n+1)
    affine = 0
    for i, (a,b) in enumerate(chords):
        affine |= ((a%2) ^ int(a>b)) << i
        inv[i] ^= 1 << n
        inv[n] ^= 1 << i
        x,y = sorted((a,b))
        for j,(c,d) in enumerate(chords[:i]):
            if (x<c<y) != (x<d<y):
                cross[i] |= 1 << j
                cross[j] |= 1 << i
            if (a<c) != (b<d):
                inv[i] |= 1 << j
                inv[j] |= 1 << i
    return ((cross,0),(inv,affine))


def split_form(chords, group, cross=None):
    """Keep crossings inside each part. The last (wrap) bit is unused."""
    n = len(chords)
    if not isinstance(group,int) or group < 0 or group >> n:
        raise ValueError("expected a subset of the chords")
    if cross is None:
        cross = matrices(chords)[0][0]
    same = sum(1 << i for i,(u,v) in enumerate(chords) if u%2 == v%2)
    rows = [row & (group if (group >> i) & 1 else ~group)
            for i,row in enumerate(cross[:n])]
    rows.append(0)
    return rows, group & same


def _split_diagonal(rows,group):
    # Keep the original order on each side. Optimize the diagonal
    # separately, since two cliques may require different completions.
    diag = 0
    for cls in (group,~group):
        indices = [i for i in range(len(rows)-1) if (cls >> i) & 1]
        block = [sum(((rows[i] >> j) & 1) << h for h,j in enumerate(indices))
                 for i in indices]
        d = _completion(block)
        diag |= sum(((d >> h) & 1) << i for h,i in enumerate(indices))
    return diag


def certificate(chords, *, groups=(), search=None):
    """Optionally try extra partition masks and a bounded 2-SAT search."""
    chords = list(chords)
    best = None
    for sequence in (chords, [tuple(sorted(e)) for e in chords],
                     [(u,v) if u%2 == 0 else (v,u) for u,v in chords]):
        for rows,affine in matrices(sequence):
            diag = _completion(rows)
            basis, adjust = _signs(rows, diag)
            key = (len(basis), bin(diag).count("1"))
            if best is None or key < best[0]:
                best = key,(basis,adjust ^ affine,diag)
    cross = matrices(chords)[0][0]
    masks = set(groups)
    for p in range(2):
        masks.add(sum(1 << i for i,(u,v) in enumerate(chords) if u%2 == v%2 == p))
    masks.add(sum(1 << i for i,(u,v) in enumerate(chords) if u%2 != v%2))
    if search is not None:
        from wheel_search import partition
        group = partition(cross[:-1],search)
        if group is not None:
            masks.add(group)
    for group in sorted(masks):
        rows,affine = split_form(chords,group,cross)
        diag = _split_diagonal(rows,group)
        basis,adjust = _signs(rows,diag)
        key = (len(basis),bin(diag).count('1'))
        if key < best[0]:
            best = key,(basis,adjust ^ affine,diag)
    return best[1]


def find_chords(N, chords, r, red_chords=False, *, groups=(), search=None):
    """Return selected chord pairs (possibly empty), or None if impossible."""
    chords = list(chords)
    pts = [v for e in chords for v in e]
    if (not isinstance(N,int) or N < 1 or not isinstance(r,int) or
            any(len(e) != 2 for e in chords) or len(set(pts)) != len(pts)
            or any(not isinstance(v,int) or not 0 <= v < 2*N for v in pts)):
        raise ValueError("expected a nonempty ring and a disjoint chord set")
    colours = ([red_chords]*len(chords) if isinstance(red_chords,int)
               else list(red_chords))
    if len(colours) != len(chords) or any(c not in (0,1) for c in colours):
        raise ValueError("expected one red bit per chord")
    if r < 0 or r > N:
        return None
    if r == 0 or r == N:
        return []
    basis, adjust, diag = certificate(chords,groups=groups,search=search)
    edges = [(u,v,int(c)) for (u,v),c in zip(chords,colours)]+[(0,2*N-1,1)]
    edges.extend((i,i+1,i%2) for i in range(2*N-1))
    scores = [(diag >> i) & 1 for i in range(len(edges))]
    for z in range(1 << len(basis)):
        mask = adjust
        for i,b in enumerate(basis):
            if (z >> i) & 1:
                mask ^= b
        witness = probe(2*N,edges,r,scores,mask)
        if witness is not None:
            return [chords[i] for i in witness if i < len(chords)]
    return None


def _pairings(seq):
    if not seq:
        yield []
        return
    for i in range(1,len(seq)):
        for tail in _pairings(seq[1:i]+seq[i+1:]):
            yield [(seq[0],seq[i])]+tail


def _test():
    from chord_offsets import _red_counts
    from random import Random
    rng = Random(940035)
    classes = 0
    for n in range(1,9):
        for trial in range(100):
            rows = [0]*n
            for i,j in combinations(range(n),2):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            diag = _completion(rows)
            basis, adjust = _signs(rows,diag)
            if n <= 6:
                opt = min(len(_basis(a ^ (d & (1 << i)) for i,a in enumerate(rows)))
                          for d in range(1 << n))
                assert len(basis) <= 3*opt
            seen = {}
            for x in range(1 << n):
                key = tuple(_parity(x & y) for y in basis)
                value = (bin(diag & x).count('1')+2*(_q(rows,x)+_parity(adjust & x)))%4
                assert seen.setdefault(key,value) == value
                classes += 1
    print(classes,"binary sign tests")
    totals = [0,0]
    for N in range(1,6):
        for chords in _pairings(list(range(2*N))):
            chords = [(a,b) if rng.randrange(2) else (b,a) for a,b in chords]
            (cross,_),(inv,affine) = matrices(chords)
            for x in range(1,1 << N):
                pts = sorted(v for i,e in enumerate(chords) if (x >> i) & 1 for v in e)
                if any((a-b)%2 == 0 for a,b in zip(pts,pts[1:]+pts[:1])):
                    continue
                y = x | ((pts[0]%2) << N)
                assert _q(cross,y) == (_q(inv,y) ^ _parity(y & affine))
                totals[0] += 1
            if N == 5 and rng.randrange(8):
                continue
            counts = _red_counts(N,chords)
            for red, r in product(range(2),range(N+1)):
                subset = find_chords(N,chords,r,bool(red))
                if red:
                    # Recolour and rotate to an all-blue chord instance.
                    shifted = [((u-1)%(2*N),(v-1)%(2*N)) for u,v in chords]
                    valid = N-r in _red_counts(N,shifted)
                else:
                    valid = r in counts
                assert (subset is not None) == valid
                if subset is not None:
                    assert (r-len(subset)*red) in _red_counts(N,subset,True)
                totals[1] += 1
    print(totals[0],"endpoint identities and",totals[1],"graph-target checks")
    mixed = 0
    for N in range(2,6):
        for trial in range(30):
            endpoints = list(range(2*N))
            rng.shuffle(endpoints)
            chords = list(zip(endpoints[::2],endpoints[1::2]))
            colours = [rng.randrange(2) for _ in chords]
            attainable = set()
            for x in range(1 << N):
                chosen = [e for i,e in enumerate(chords) if (x >> i) & 1]
                extra = sum(colours[i] for i in range(N) if (x >> i) & 1)
                attainable.update(v+extra for v in _red_counts(N,chosen,True))
            for r in range(N+1):
                subset = find_chords(N,chords,r,colours)
                assert (subset is not None) == (r in attainable)
                if subset is not None:
                    extra = sum(colours[chords.index(e)] for e in subset)
                    assert r-extra in _red_counts(N,subset,True)
                mixed += 1
    print(mixed,"mixed-colour checks")


if __name__ == "__main__":
    _test()
