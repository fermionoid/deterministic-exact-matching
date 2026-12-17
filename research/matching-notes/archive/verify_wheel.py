"""Compare chord sign splits and the paired-wheel reduction with explicit matching."""
from collections import Counter
from itertools import product
from random import Random
from chord_offsets import _red_counts
from chord_rank import (_basis, _pairings, _parity, _q, certificate, find_chords,
                        matrices, split_form)


def tree_cost(n, chords, mask):
    # Literally form and test the wheel, independent of the segment argument.
    parent = list(range(n+1))
    def root(u):
        while u != parent[u]:
            u = parent[u]
        return u

    count = cost = 0
    for h,(a,b) in enumerate(chords):
        assert a%2 == b%2
        if mask >> h & 1 != a%2:
            continue
        for t in (a,b):
            i = t//2
            x,y = root(i), root(n if t%2 else (i-1)%n)
            if x == y:
                return None
            parent[x] = y
            cost += i+t%2
            count += 1
    return cost if count == n else None


def check_wheel(n,chords,stats):
    for mask in range(1 << n):
        chosen = [e for j,e in enumerate(chords) if mask >> j & 1]
        possible = {w+len(chosen) for w in _red_counts(n,chosen,True)}
        w = tree_cost(n,chords,mask)
        stats['wheel subsets'] += 1
        assert (w is not None) == bool(mask and possible)
        if w is not None:
            stats['paired trees'] += 1
            assert len(possible) == 1
            assert (w-n*(n-1)//2-possible.pop())%n == 0
            if n%4 == 0:
                assert (w%n == 0) == (n//2 in {j+len(chosen) for j in _red_counts(n,chosen,True)})


def check_sign(n,chords,stats,rng):
    (cross,_),(inv,affine) = matrices(chords)
    feasible = []
    colors = [rng.randrange(2) for _ in chords]
    attainable = set()
    for mask in range(1 << len(chords)):
        indices = [j for j in range(len(chords)) if mask >> j & 1]
        counts = _red_counts(n,[chords[j] for j in indices],True)
        if not counts:
            continue
        attainable.update(w+sum(colors[j] for j in indices) for w in counts)
        feasible.append((mask,_q(cross,mask)))
    for group in range(1 << len(chords)):
        rows,linear = split_form(chords,group)
        changed = [e[::-1] if group >> i & 1 else e for i,e in enumerate(chords)]
        inv2,affine2 = matrices(changed)[1]
        assert [x^y^z for x,y,z in zip(cross,inv,inv2)] == rows
        assert affine ^ affine2 == linear
        for mask,q in feasible:
            assert _q(rows,mask)^_parity(mask & linear) == q
            stats['sign equations'] += 1
    if n <= 4 or not rng.randrange(10):
        for r in range(n+1):
            group = rng.randrange(1 << len(chords))
            solution = find_chords(n,chords,r,colors,groups=[group],search=1)
            assert (solution is not None) == (r in attainable)
            if solution is not None:
                extra = sum(colors[chords.index(e)] for e in solution)
                assert r-extra in _red_counts(n,solution,True)
            stats['mixed targets'] += 1


def family(d):
    m = d*d
    edges = [(2*i,2*(i+m)) for i in range(m)]
    for lo,hi in ((0,m),(m,m+d),(m+d,2*m)):
        c = (lo+hi)//2
        pairs = [(i,lo+hi-1-i) for i in range(lo,c-2)]
        pairs.extend(((c-2,c),(c-1,c+1)))
        edges.extend((2*i+1,2*j+1) for i,j in pairs)
    return edges


def main():
    stats = Counter()
    rng = Random(126034)
    for n in range(1,6):
        for edges in _pairings(list(range(2*n))):
            oriented = [e if rng.randrange(2) else e[::-1] for e in edges]
            check_sign(n,oriented,stats,rng)
        for _ in range(15):
            order = list(range(2*n))
            rng.shuffle(order)
            h = rng.randrange(n+1)
            check_sign(n,list(zip(order[:2*h:2],order[1:2*h:2])),stats,rng)
    for n in (2,4,6):
        for ll,rr in product(_pairings(list(range(0,2*n,2))),
                             _pairings(list(range(1,2*n,2)))):
            check_wheel(n,ll+rr,stats)
    for _ in range(100):
        pts = []
        for p in (0,1):
            z = list(range(p,16,2))
            rng.shuffle(z)
            pts.extend(zip(z[::2],z[1::2]))
        check_wheel(8,pts,stats)
    print(stats)
    for d in (4,6,8,12,16):
        chords = family(d)
        n = d*d
        assert sorted(x for chord in chords for x in chord) == list(range(4*n))
        ranks = len(certificate(chords)[0])
        cross = matrices(chords)[0][0]
        block = [row >> n for row in cross[:n]]
        assert len(_basis(block)) >= n//2-2
        assert ranks <= 4
        print('d',d,'raw cross-block rank',len(_basis(block)),'split rank',ranks)


if __name__ == '__main__':
    main()
