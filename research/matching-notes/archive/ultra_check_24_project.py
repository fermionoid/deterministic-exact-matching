"""Find a certificate over F2 supported on one row and one column."""
from itertools import permutations,product
from ultra_check_24_cubic import E


def projection(n,low,y):
    # Sites (row i,column j), choices labeled by partner index, side distinguished.
    # A cheap permutation imposes equality of the two corresponding unknowns.
    for i,j in product(range(n),repeat=2):
        label=list(range(2*n))
        for p in low:
            a,b=label[p[i]],label[n+p.index(j)]
            if a!=b: label=[a if t==b else t for t in label]
        if label[y[i]]!=label[n+y.index(j)]:
            S=[a for a,v in enumerate(label) if v==label[y[i]]]
            assert all((p[i] in S)==(n+p.index(j) in S) for p in low)
            assert (y[i] in S)!=(n+y.index(j) in S)
            return i,j,S
    return None


def deletions():
    val={(i,j):c for i,j,c,t in E}
    P=[p for p in permutations(range(5)) if all(e in val for e in enumerate(p))]
    W={p:sum(val[e] for e in enumerate(p)) for p in P}
    for ij in [None]+list(val):
        rem=[p for p in P if ij not in list(enumerate(p))]
        low=[p for p in rem if W[p]<=3]
        Y=[p for p in rem if W[p]==4]
        cert=[projection(5,low,p) for p in Y]
        print(ij,len(low),len(Y),sum(x is not None for x in cert))
        assert Y
        if ij is None:assert not any(cert)
        else: assert all(cert)


if __name__=='__main__':deletions()
