"""Independent direct tilings and signed minors for paired_ridges.py, Python 3.11."""
from itertools import permutations, combinations
from random import Random
from collections import Counter
from paired_ridges import Pencil, compute, rank, shared_degree
from math import prod


def pf_path(A, L, T):
    """T is ordered. Read forced pairs from runs, then reorder to T order."""
    if not T:
        return 1
    if len(set(T)) < len(T):
        return 0
    start = next(i for i,v in enumerate(L) if v not in T)
    used = [L[(start+j)%len(L)] for j in range(1,len(L)) if L[(start+j)%len(L)] in T]
    val = prod(A[i][j] for i,j in zip(used[::2],used[1::2]))
    if not val:
        return 0
    order = [T.index(v) for v in used]
    sign = sum(u>v for u,v in combinations(order,2))
    return (-1)**sign * val


def genus(P, d):
    z = P.U
    c = 0
    H = [[0]*P.n for _ in z]
    count = 0
    for T in combinations(z,2*d):
        val = pf_path(P.A,P.U,T)*pf_path(P.B,P.V,T)
        if val:
            c += val*prod(P.x[i] for i in T)
            count += 1
    for R in combinations(z,2*d-1):
        a = [pf_path(P.A,P.U,(i,)+R) for i in z]
        b = [pf_path(P.B,P.V,(i,)+R) for i in z]
        for i,s in enumerate(a):
            if not s:
                continue
            for j,t in enumerate(b):
                if t:
                    H[i][j] += s*t*prod(P.x[h] for h in R)
    assert H==P.G[d-1] and c==P.P[d] and rank(H)==P.n-1
    return count


def tiling(order,T):
    n = len(order)
    ids = [i for i,x in enumerate(order) if x not in T]
    return all((j-i)%2 for i,j in zip(ids,ids[1:]+[ids[0]+n]))


def tree(z,edges):
    sets = [{v} for v in z]
    for a,b in edges:
        x,y = (next(S for S in sets if v in S) for v in (a,b))
        assert x != y
        sets.remove(x)
        sets.remove(y)
        sets.append(x|y)
    assert len(sets)==1


def check(V,rng,stats,full):
    n=len(V)
    P=Pencil(V,rng.randrange(n))
    stats["permutations"] += 1
    stats["gcd_moves"]+=P.shifts
    stats["final_shifts"]+=bool(P.delta)
    for d in range(1,P.m+1):
        stats["layers"]+=1
        expected = genus(P,d) if full else None
        diag = P.diagonal(d)
        if diag:
            assert len(diag)==2*d and tiling(P.U,diag) and tiling(P.V,diag)
            stats["diagonal_hit"]+=1
        elif expected:
            stats["diagonal_miss"]+=1
            if stats["diagonal_miss"] == 1:
                print("miss",V,d,P.x,P.P,flush=True)
        rows = P.trees(d)
        assert len(rows)==n-1==len({R for R,a,b in rows})
        tree(P.U, [a for R,a,b in rows])
        tree(P.U, [b for R,a,b in rows])
        for R,a,b in rows:
            assert len(set(R))==2*d-1
            for L,pair in ((P.U,a),(P.V,b)):
                assert pair==tuple(v for v in P.U if v not in R and tiling(L,R+(v,)))
        stats["tree_edges"]+=n-1


def main():
    stats=Counter()
    rng=Random(120)
    for n in (3,5,7):
        for T in permutations(range(1,n)):
            if T[0]<T[-1]:
                check((0,)+T,rng,stats,True)
    for n,reps in [(9,24),(11,8),(13,3),(15,2)]:
        for _ in range(reps):
            check(tuple(rng.sample(range(n),n)),rng,stats,n<=11)
    print(dict(stats),flush=True)


if __name__ == '__main__':
    main()
