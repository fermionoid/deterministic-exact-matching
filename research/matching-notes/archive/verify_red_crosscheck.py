"""Compare the two independent parameterizations with exact subset DP."""
from collections import Counter
from itertools import combinations
from random import Random
from penalty import solve as penalty
from red_barriers import solve as barriers
from verify_red_chain import reference


def main():
    rng = Random(102097)
    stats = Counter()
    def test(n,E):
        expected = set(reference(n,E)(frozenset(range(n))))
        stats['cases'] += 1
        stats['infeasible'] += int(not expected)
        stats['holes'] += int(bool(expected) and max(expected)-min(expected)+1>len(expected))
        stats['parallel'] += int(len(set(tuple(sorted((a,b))) for a,b,c in E))<len(E))
        for alg in (barriers,penalty):
            out = alg(n,E)
            assert set(out)==expected
            for c,M in out.items():
                assert sum(E[i][2] for i in M)==c
                assert sorted(v for i in M for v in E[i][:2])==list(range(n))
                stats['witnesses'] += 1
    test(0,[])
    for n in (4,6,8,10,12):
        test(n,[(i,(i+1)%n,i%2) for i in range(n)])
    for n in (2,4,6,8,10):
        for _ in range(45):
            E = [(a,b,rng.randrange(2)) for a,b in combinations(range(n),2)
                 if not rng.randrange(4)]
            if rng.randrange(2):
                E.extend((i,i+1,0) for i in range(0,n,2))
            if E and rng.randrange(2):
                u,v,c = rng.choice(E)
                E.extend(((v,u,c),(u,v,1-c),(v,v,1)))
            rng.shuffle(E)
            test(n,E)
    print(stats)


if __name__=='__main__':
    main()
