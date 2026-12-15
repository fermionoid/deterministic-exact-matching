"""Complete comparison against a separate vertex-subset DP for §102."""
from collections import Counter
from itertools import product,combinations
from random import Random
from red_barriers import solve,decide
from verify_red_chain import ladder,reference
from verify_red_cover import joined
from verify_penalty_gap import paths,both,cycles


def expand(rng,E,a,n):
    # Replace a vertex by a triangle with each old incident edge routed
    # independently. This is a stress test, not a promised tight cut.
    B = (a,n,n+1)
    out = [(rng.choice(B) if u==a else u,rng.choice(B) if v==a else v,c)
           for u,v,c in E]
    out.extend((u,v,rng.randrange(2)) for u,v in combinations(B,2))
    return n+2,out


def main():
    rng = Random(102163)
    summary,events = Counter(),Counter()
    def test(n,E):
        s = Counter()
        out = solve(n,E,s)
        reference_table = reference(n,E)(frozenset(range(n)))
        assert set(out)==set(reference_table),(n,E,out,reference_table)
        if out:
            assert max(out)==s['k']
            assert sorted(set(out))==sorted(set(reference_table))
        for c,M in out.items():
            assert sorted(v for i in M for v in E[i][:2])==list(range(n))
            assert sum(E[i][2] for i in M)==c
        summary['cases'] += 1
        summary['witnesses'] += len(out)
        summary['no PM'] += int(not out)
        summary['holes'] += int(bool(out) and len(out)<max(out)-min(out)+1)
        summary['both kinds'] += int(bool(s['bicritical'] and s['bipartite']))
        summary['many pieces'] += int(s['local calls']>=5)
        summary['positive d'] += int(s['d']>0)
        events.update(s)
    for n in (0,2,4):
        pairs = list(combinations(range(n),2))
        for values in product(range(3),repeat=len(pairs)):
            test(n,[(x,y,c-1) for (x,y),c in zip(pairs,values) if c])
    assert not decide(2**64,[],2) and not decide(0,[],-1)
    assert decide(0,[],0) and not decide(0,[],1)
    for n in (3,6,8,10,12):
        for _ in range(55):
            E = [(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
                 if rng.randrange(4)==0]
            if rng.randrange(3):
                E.extend((v,v+1,0) for v in range(0,n-1,2))
            if E:
                a,b,c = rng.choice(E)
                E.extend([(b,a,c),(a,b,1-c),(a,a,1)])
            rng.shuffle(E)
            test(n,E)
    for _ in range(90):
        n = 6
        E = [(u,v,rng.randrange(2)) for u,v in product(range(3),range(3,6))]
        for j in range(rng.randrange(1,5)):
            n,E = expand(rng,E,rng.randrange(n),n)
        rng.shuffle(E)
        test(n,E)
    for n in (6,8,10,12):
        test(n,[(v,(v+1)%n,v%2) for v in range(n)])
    for m in (4,7,10):
        test(*ladder(m)[:2])
    test(*joined(5,6))
    test(*paths(2,3))
    test(*both(1,3))
    test(*cycles(3))
    assert all(summary[key] for key in ('holes','both kinds','many pieces','positive d'))
    assert events['bad'] and events['marked']
    print(summary,events)


if __name__=='__main__':
    main()
