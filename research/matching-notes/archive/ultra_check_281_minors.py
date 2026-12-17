"""Integer check for the graph interface, not a test of compactness.
Enumerate *all* square minors incl. nonprincipal and overlapping row/column
sets, with baseline edges fixed to 1, and independent parallel edges.
"""
from itertools import combinations, permutations, product
from collections import defaultdict, Counter


def check(n, parallels):
    mat = {}
    idx = 0
    for a,b in combinations(range(n),2):
        ids=[]
        base=(a%2==0 and b==a+1)
        if base:
            ids.append(0)
        if not base or parallels:
            idx+=1
            ids.append(idx)
        mat[a,b]=mat[b,a]=ids
    hist=Counter()
    allmin=nz=0
    for t in range(n+1):
        for row in combinations(range(n),t):
            for col in combinations(range(n),t):
                allmin+=1
                coeff=defaultdict(int)
                for pi in permutations(col):
                    if any(a==b for a,b in zip(row,pi)):
                        continue
                    j=sum(a>b for a,b in zip(row,pi))
                    j+=sum(a>b for a,b in combinations(pi,2))
                    sign=1-2*(j%2)
                    for mon in product(*(mat[a,b] for a,b in zip(row,pi))):
                        key=tuple(sorted(i for i in mon if i))
                        coeff[key]+=sign
                nonzero={abs(c) for c in coeff.values() if c}
                assert all(c&(c-1)==0 for c in nonzero)
                for p in [3,5,7,11]:
                    assert bool(nonzero)==any(c%p for c in nonzero)
                nz+=bool(nonzero)
                hist.update(map(abs,coeff.values()))
    print(n,parallels,allmin,nz,sorted(hist.items()))


if __name__=="__main__":
    check(6,True)
    check(7,False)
    check(7,True)

