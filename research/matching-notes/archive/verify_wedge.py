"""Exhaustive low-order checks for Section 89 with exact polynomials."""
from collections import Counter
from itertools import combinations
from random import Random

from exposure import Shore
from exposure_network import network
from exposure_wedge import (reduce_system, _wedge, _cramer, _exterior,
                            wedge_table, solve)
from verify_exposure import costs, subsets


def test_network(sources,rules,rng,stats):
    F,R = reduce_system(sources,rules)
    W = sorted([*sources,*rules])
    old = [_cramer(sources,(),rules,v)[0] for v in W]
    new = [_cramer(sources,F,R,v)[0] for v in W]
    assert max(map(len,R.values()),default=0) < len(sources)
    edges = list(combinations(W,2))
    for _ in range(4):
        rng.shuffle(edges)
        oldB,newB = [],[]
        for a,b in edges:
            A = _wedge(old[a],old[b])
            B = _wedge(new[a],new[b])
            if len(oldB)==len(A):
                break
            assert bool(_exterior(oldB+[A]))==bool(_exterior(newB+[B]))
            if _exterior(newB+[B]):
                oldB.append(A)
                newB.append(B)
            stats['symbolic comparisons'] += 1
    stats['systems'] += 1
    stats['cyclic residual'] += int(any(i in R.get(j,()) for i in R for j in R[i]))


def check(n,E,C,stats):
    V = frozenset(range(n))
    N = frozenset(x for a,b,c in C if a!=b for x in (a,b))
    H = [(a,b,0) for a,b in E]
    S = Shore(n,E,N)
    keep = wedge_table(S,C,stats)
    ans = solve(n,E,C)
    assert set(ans) == costs(V,H+C)
    stats['graphs'] += 1
    stats['removed'] += len(C)-len(keep)
    for c,(I,J) in ans.items():
        edges = [C[i] for i in I]+[H[i] for i in J]
        assert sorted(x for a,b,cost in edges for x in (a,b)) == list(range(n))
        assert sum(cost for a,b,cost in edges)==c
        stats['witnesses'] += 1
    feasible = {S for S in subsets(N) if costs(V-S,H)}
    def extensions(T,ids):
        return {c for i in ids for a,b,c in (C[i],)
                if a!=b and a not in T and b not in T and (T|{a,b}) in feasible}
    for T in subsets(N):
        assert extensions(T,range(len(C)))==extensions(T,keep)
        stats['extensions'] += 1


def example():
    # Hidden point z in exposure_flats.md, §7. Give each terminal a
    # separate incidence with its left copy. Only the last pair can join w.
    sources = (0,1,2)
    z = 3
    rules = {v:sources for v in range(3,9)}
    pairs = []
    for i in range(4):
        a,b = 9+2*i,10+2*i
        rules[a]=rules[b]=(z,4+i) if i<3 else (7,8)
        pairs.append((a,b,1))
    w = 17
    rules[w]=(z,)
    E = [(18+v-3,x) for v in rules for x in (v,*rules[v])]
    S = Shore(33,E,range(18))
    keep = wedge_table(S,pairs)
    assert keep == [0,1,3],keep
    assert [i for i,(a,b,c) in enumerate(pairs)
            if S.complete({a,b,w}) is not None] == [3]
    print('hidden port: kept',keep,'unique compatible ID 3')


def main():
    rng = Random(892521)
    stats = Counter()
    for d in (2,3):
        n = d+2
        for arcs in subsets((u,v) for u in range(n) for v in range(d,n) if u!=v):
            rules = {v:tuple(u for u in range(n) if (u,v) in arcs) for v in range(d,n)}
            test_network(tuple(range(d)),rules,rng,stats)
    print(stats)
    example()
    for n in (0,2,4):
        pairs = list(combinations(range(n),2))
        for E in subsets(pairs):
            for C in subsets(pairs):
                check(n,list(E),[(a,b,1) for a,b in C],stats)
    for _ in range(320):
        n = rng.choice([5,6,7,8])
        E = [e for e in combinations(range(n),2) if rng.randrange(3)==0]
        p = rng.randrange(2,min(n,6)+1)
        C = [(u,v,rng.choice([1,1,-2])) for u,v in combinations(range(p),2)
             if rng.randrange(2)]
        if C:
            C.append(C[0])
        check(n,E,C,stats)
    print(stats)
    for p,d in ((8,2),(16,4)):
        E = []
        for j in range(p, p+5*(p-d), 5):
            E.extend((j+i,j+(i+1)%5) for i in range(5))
            E.extend((j+i,v) for i in range(5) for v in range(p))
        C = [(i,i+1,1) for i in range(0,p,2)]
        S = Shore(p+5*(p-d),E,range(p))
        t = Counter()
        keep = wedge_table(S,C,t)
        assert len(keep) == d*(d-1)//2 and t['max cone']==0
        assert set(solve(S.n,E,C)) == set(range(d//2+1))
        print('5-cycles',p-d,'rank',d,'kept',len(keep),'of',len(C),t)


if __name__=='__main__':
    main()
