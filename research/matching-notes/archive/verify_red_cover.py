"""Tests for intersecting several cut chains, including two active chains."""
from collections import Counter
from itertools import combinations
from random import Random
from red_cover import solve
from verify_red_chain import ladder,reference
from verify_penalty_gap import paths,both,cycles


def joined(m,t):
    n,E,N = ladder(m)
    p,F,J = ladder(t)
    E.extend((a+n,b+n,c) for a,b,c in F)
    E.extend((u,v+n,0) for u in (3,4) for v in (3,4))
    return n+p,E


def main():
    stats = Counter()
    def check(n,E):
        s = Counter()
        answer = solve(n,E,stats=s)
        exact = reference(n,E)(frozenset(range(n)))
        assert set(answer)==set(exact)
        assert s['cover bound']<=(4*s['holes']+2)*max(exact)+s['holes']
        stats['direct checks'] += 1
        stats['witnesses'] += len(answer)
        stats['multiple chains'] += int(s['active chains']>1)
        stats['cuts'] += s['cuts']
        stats['multiple pairs of holes'] += int(s['holes']>2)
        stats['reduced maximum'] += int(s['max cover']<2*s['red matching'])
        return s
    rng = Random(10108)
    for n in (4,6,8,10,12):
        for _ in range(40):
            # A spanning odd cycle plus a universal vertex is bicritical.
            E = [(i,(i+1)%(n-1),rng.randrange(2)) for i in range(n-1)]
            E.extend((n-1,i,rng.randrange(2)) for i in range(n-1))
            E.extend((i,j,rng.randrange(2)) for i,j in combinations(range(n),2)
                     if not rng.randrange(5))
            E.extend([(0,0,1),(1,0,1)])
            rng.shuffle(E)
            check(n,E)
    for m in (1,2,3):
        check(*paths(m,3))
    check(*cycles(3))
    check(*both(1,4))
    for m in range(1,11):
        check(*ladder(m)[:2])
    for m,t in [(3,5),(5,6),(6,7),(7,7)]:
        s = check(*joined(m,t))
        assert s['holes']==4
    assert stats['multiple chains'] and stats['reduced maximum']
    print(stats)


if __name__=='__main__':
    main()
