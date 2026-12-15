"""Independent checks for Section 96."""
from collections import Counter
from itertools import combinations
from random import Random
from odd_modules import solve,maximum
from verify_exposure import costs


def rings(m,h=1):
    """m five-cycles, each assigned to one of h trigger vertices."""
    E,I = [],[]
    for i in range(m):
        a = 5*i
        start = len(E)
        E.extend((a+j,a+j+1,0) for j in range(4))
        E.append((a,a+4,1))
        I.append(tuple(range(start,start+5)))
        E.extend((a+j,5*m+i%h,0) for j in (1,3))
        E.extend((a+j,5*b+t,0) for b in range(i) for j in (0,2,4)
                 for t in (0,2,4))
    return 5*m+h,E,I


def verify(n,E,I,counts):
    local = Counter()
    ans = solve(n,E,I,local)
    truth = costs(frozenset(range(n)),E)
    assert set(ans)==truth,(E,I,ans,truth)
    assert not truth or local['maximum']==max(truth)
    counts['cases'] += 1
    counts['witnesses'] += len(ans)
    counts['branches'] += local['branches']
    if local['deficit']:
        counts['positive deficit'] += 1
    return local


def main():
    stats = Counter()
    rng = Random(96115)
    for n,triples in [(6,[(0,1,2),(0,3,4)]),(8,[(1,2,3),(3,4,5),(5,6,7)])]:
        for _ in range(45):
            E,I = [],[]
            for tri in triples:
                s = len(E)
                E.extend((u,v,w) for (u,v),w in zip(combinations(tri,2),
                                                      (rng.randrange(1,3),0,0)))
                I.append([s,s+1,s+2])
            E.extend((u,v,0) for u,v in combinations(range(n),2)
                     if rng.randrange(6)==0)
            E.extend((u,u+1,0) for u in range(0,n,2))
            verify(n,E,I,stats)
    # Each trigger has at most one neighbor in the matching.
    for m,h in [(1,1),(3,1),(2,2)]:
        n,E,I = rings(m,h)
        local = verify(n,E,I,stats)
        assert local['largest layer budget']<=2*h
        print(m,h,local,flush=True)
        if m==3:
            for u,v in combinations(range(n),2):
                kept = [e for e in E if not {u,v}.intersection(e[:2])]
                assert len(maximum(n,kept))*2==n-2
    # A five-cycle can use its red pair with both hot ports and the middle
    # ordinary vertex exposed. This must be rejected by the hypothesis test.
    E = [(i,i+1,0) for i in range(4)]+[(0,4,1),(1,5,0),(3,6,0),(2,7,0)]
    try:
        solve(8,E,[range(5)])
    except ValueError as ex:
        assert "without local saturation" in str(ex)
    else:
        raise AssertionError("missing rejection")
    print(stats,flush=True)


if __name__=='__main__':
    main()
