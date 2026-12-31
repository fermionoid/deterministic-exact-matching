"""Check Section 47 including the reduction in the cover parameter."""
from collections import Counter
from itertools import combinations
from random import Random

from tight_span import spectrum
from verify_general_span import truth


def example(q):
    E = [(5*i+j,5*i+(j+1)%5,0) for i in range(q) for j in range(5)]
    E += [(u,5*q+j,int(u<5*q//2)) for u in range(5*q) for j in range(q)]
    E.append((0,5*q,0))
    return E


def check(n,E,D,exact=None):
    stats = {}
    out = spectrum(n,E,stats)
    assert set(out)==(truth(n,E) if exact is None else exact)
    D['graphs'] += 1
    D['witnesses'] += len(out)
    D['cut nodes'] += stats['cuts']
    D['local queries'] += stats['queries']
    D['improved'] += stats['max_local']<stats['global_span']
    for s,M in out.items():
        assert sorted(v for e in M for v in E[e][:2])==list(range(n))
        assert sum(E[e][2] for e in M)==s
    return stats


def main():
    rng = Random(47047)
    D = Counter()
    for n in (0,2,4,6,8,10):
        for i in range(140):
            E = [(x,y,rng.randrange(2)) for x,y in combinations(range(n),2)
                 if rng.random()<.38 or (y==x+1 and x%2==0 and rng.random()<.8)]
            if E and i%2:
                x,y,a = rng.choice(E)
                E += [(y,x,1-a)]
            check(n,E,D)
    for q in (4,8):
        E = example(q)
        stats = check(q*6,E,D,{q//2-1,q//2})
        print('bags',q,stats)
        assert stats['global_span']==2*q and stats['max_local']==2
    print(D)


if __name__=='__main__':
    main()
