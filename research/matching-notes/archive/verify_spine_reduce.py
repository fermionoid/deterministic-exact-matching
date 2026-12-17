"""Check the reduction with a subset-DP oracle. The oracle is exponential."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from price_forest import penalty
from spine_reduce import solve
from verify_red_chain import ladder,reference,bicritical


def check(n,E,stats,mode=None):
    @lru_cache(None)
    def direct(n,E):
        return reference(n,E)
    def inspect(n,E,T):
        assert bicritical(n,E)
        assert max(direct(n,E)(T.V))==T.k
        stats['bicritical checks'] += 1
    def select(n,E,T):
        if not mode:
            return T.W
        rev = tuple(reversed(E)) if mode=='reverse' else E
        chosen = direct(n,rev)(T.V)[T.k]
        return [len(E)-1-i if mode=='reverse' else i for i in chosen]
    def oracle(n,E,U,L,bound):
        K,_ = penalty(U,E,L)
        assert 0<=K<=bound
        return direct(n,E)(U)
    out = solve(n,E,oracle,stats,select,inspect)
    assert set(out)==set(reference(n,E)(frozenset(range(n))))
    for w,I in out.items():
        assert sorted(v for i in I for v in E[i][:2])==list(range(n))
        assert sum(E[i][2] for i in I)==w
        stats['witnesses'] += 1
    stats['inputs'] += 1


def main():
    rng = Random(105103)
    stats = Counter()
    for n in (4,6,8,10,12,14):
        for j in range(25):
            E = [(u,v,rng.randrange(6)) for u,v in combinations(range(n),2)
                 if rng.randrange(3)]
            if j%2 and E:
                E.extend([(E[0][1],E[0][0],0),(n-1,n-1,1)])
            if bicritical(n,E):
                check(n,E,stats)
    for m in (3,6,9,14,17):
        n,E,N = ladder(m)
        check(n,E,stats)
        if m>=14:
            check(n,E,stats,'first')
            check(n,E,stats,'reverse')
    assert stats['twig queries'] and stats['rounds'] and stats['cuts']
    print(stats)


if __name__=='__main__':
    main()
