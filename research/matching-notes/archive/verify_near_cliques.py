"""Compare the radius algorithm to full enumeration, including edge IDs."""
from collections import Counter
from itertools import combinations
from random import Random
from sys import argv

from near_cliques import bounded,with_core


def all_pm(n,E):
    def rec(S):
        if not S:
            yield frozenset()
            return
        x = min(S)
        for e,(u,v,w) in enumerate(E):
            if x in (u,v) and u!=v and u in S and v in S:
                for M in rec(S-{u,v}):
                    yield M|{e}
    return list(rec(set(range(n))))


def verify(n,E,M,r):
    assert sorted(x for e in M for x in E[e][:2])==list(range(n))
    assert sum(E[e][2] for e in M)==r


def check(n,E,A,stats):
    sols = all_pm(n,E)
    best = {}
    for M in sols:
        w = sum(E[e][2] for e in M)
        best[w] = min(best.get(w,n+1),len(A-M))
    for radius in range(n//2+1):
        for r in range(n//2+1):
            M = bounded(n,E,sorted(A),r,radius)
            assert (M is not None)==(best.get(r,n+1)<=radius),(E,A,radius,r,M,best)
            if M is not None:
                verify(n,E,M,r)
                assert len(A-set(M))<=radius
                stats['witnesses'] += 1
            stats['radius targets'] += 1
    stats['graphs'] += 1


def main():
    rng = Random(560056)
    stats = Counter()
    for n in (0,2,4,6,8,10,12):
        for _ in range(60 if '--full' in argv else 8):
            E = [(i,i+1,rng.randrange(2)) for i in range(0,n,2)]
            E += [(i,j,rng.randrange(2)) for i,j in combinations(range(n),2)
                  if rng.random()<.35]
            if n:
                E += [(0,0,1),(1,0,1-E[0][2])]
            check(n,E,set(range(n//2)),stats)
    # The colored line graph of K4,4 has no half length 1 or 7.
    # A cross-clique edge of the majority color can repair the two odd groups.
    H = [(u,v,c) for u,v in combinations(range(16),2) for c in (0,1)
         if (u//4==v//4 if c else u%4==v%4)]
    for J in ([],[(0,1,0)],[(0,4,1)],[(0,1,0),(0,4,1)],[(0,5,0)],[(0,5,1)]):
        E = H+J
        target = {sum(E[e][2] for e in M) for M in all_pm(16,E)}
        for r in range(9):
            M = with_core(16,E,r,range(len(H)),2)
            assert (M is not None)==(r in target),(J,r,M,target)
            if M is not None:
                verify(16,E,M,r)
            stats['core targets'] += 1
    try:
        with_core(16,H+[(0,1,0)],1,range(len(H)),1)
    except ValueError:
        stats['bad bound'] += 1
    else:
        raise AssertionError('bad alpha was not detected')
    print(stats)


if __name__=='__main__':
    main()
