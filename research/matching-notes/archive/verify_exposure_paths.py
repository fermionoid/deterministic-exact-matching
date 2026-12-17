"""Check the free-graph exposure algorithm against direct matching enumeration."""
from collections import Counter
from itertools import combinations,product
from random import Random
from exposure import Shore
from exposure_network import network
from exposure_paths import solve, _Family, traces
from verify_exposure import costs, subsets


def verify(n,H,C,stats):
    local = Counter()
    ans = solve(n,H,C,local)
    free = [(a,b,0) for a,b in H]
    truth = costs(frozenset(range(n)),free+C)
    assert set(ans)==truth,(n,H,C,ans,truth)
    stats['graphs'] += 1
    stats['pruned'] += local['subset omitted']+local['frequency omitted']
    for cost,(I,J) in ans.items():
        edges = [C[i] for i in I]+[free[i] for i in J]
        assert sum(c for a,b,c in edges)==cost
        assert sorted(x for a,b,c in edges for x in (a,b))==list(range(n))
        stats['witnesses'] += 1
        if 0<2*len(I)<local['rank']:
            stats['nonempty below maximum'] += 1


def exercise_pruning(rng,stats):
    for k in (1,2,3,4):
        for b in (1,2,3):
            V = set(range(10))
            pool = [A for A in subsets(V) if len(A)==k]
            rng.shuffle(pool)
            F = _Family(k,b,stats)
            for A in pool:
                F.add(A,None)
            assert len(F.rows)<=(b+1)**k
            for Y in subsets(V):
                if len(Y)<=b:
                    assert any(Y.isdisjoint(A) for A,_ in F.rows)
                    stats['subset queries'] += 1


def switching_trace():
    # Three leaves merge at a pivot. Any one can carry the path to pivot 0
    # while the other two are frozen. A single universal branch is insufficient.
    sources = (1,2,3,4)
    rules = {0:(1,2,3)}
    T = traces(sources,rules,range(5))
    assert set(T[0])=={frozenset((0,i)) for i in (1,2,3)}
    assert not any(all(S.isdisjoint({1,2,3}-{j}) for j in (1,2,3)) for S in T[0])
    # A triangle with three distinct terminals, plus one more neighbor.
    H = [(5,6),(6,7),(5,7),(0,5),(1,5),(2,6),(3,7)]
    C = [(0,4,1),(1,2,3),(1,3,5)]
    S = Shore(8,H,range(5))
    assert network(S)==(sources,rules)
    assert solve(8,H,C)[1][0]==(0,)


def main():
    rng = Random(91377)
    stats = Counter()
    exercise_pruning(rng,stats)
    switching_trace()
    for n in (0,2,4):
        pairs = list(combinations(range(n),2))
        for H,C in product(subsets(pairs),repeat=2):
            verify(n,list(H),[(a,b,1) for a,b in C],stats)
    for n in (6,8,10):
        for _ in range(300):
            H = [(a,b) for a,b in combinations(range(n),2) if not rng.randrange(4)]
            p = rng.randrange(2,min(n,7)+1)
            C = [(a,b,rng.choice([-1,1,2])) for a,b in combinations(range(p),2)
                 if not rng.randrange(3)]
            if C:
                C.extend([C[0],(0,0,0),(C[0][1],C[0][0],1<<100)])
            verify(n,H,C,stats)
    for n in (8,10,12):
        for _ in range(100):
            H = [(i,j) for i in range(3) for j in range(i+1,3)]
            H += [(i,j) for i in range(3) for j in range(3,n) if not rng.randrange(2)]
            C = [(i,j,rng.randrange(2)) for i,j in combinations(range(3,n),2)
                 if not rng.randrange(4)]
            verify(n,H,C,stats)
    print(stats)


if __name__=='__main__':
    main()
