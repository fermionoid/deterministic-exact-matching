"""Exact expansion and independent support check. Indices in the example start at 1."""
from collections import Counter
from itertools import permutations


def basis(j):
    return tuple(int(i == j) for i in range(1, 7))


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def neg(x):
    return tuple(-a for a in x)


def pf(pairs):
    # Symbol 0 denotes the constant rank-two summands, 1..m the variable ones.
    fixed=[(basis(3),basis(4)),(basis(5),basis(6))]
    entry={}
    for i in range(6):
        for j in range(i+1,6):
            terms=Counter()
            for s,(u,v) in enumerate(fixed+pairs):
                terms[max(0,s-1)] += u[i]*v[j]-u[j]*v[i]
            entry[i,j]=[(s,a) for s,a in terms.items() if a]

    def rec(V):
        if not V:
            return {():1}
        z=Counter()
        for r in range(1,len(V)):
            for S,b in rec(V[1:r]+V[r+1:]).items():
                for s,a in entry[V[0],V[r]]:
                    T=tuple(sorted(S+(s,))) if s else S
                    z[T]+=(-1)**(r+1)*a*b
        return {S:a for S,a in z.items() if a}
    return rec(tuple(range(6)))


def support_det(m,edges):
    # Independent formal label for each nonzero entry above the diagonal.
    z=Counter()
    for p in permutations(range(1,m+1)):
        factors=[tuple(sorted((i,j))) for i,j in enumerate(p,1)]
        if any(e not in edges for e in factors):
            continue
        inv=sum(a>b for i,a in enumerate(p) for b in p[i+1:])
        z[tuple(sorted(factors))]+=(-1)**inv
    return {k:a for k,a in z.items() if a}


if __name__=="__main__":
    a,b,c,d,e,f=map(basis,range(1,7))
    for left,edges in [
        ([(a,c),(b,d),(add(a,b),add(c,d))],[(1,2),(1,3),(2,3)]),
        ([(a,c),(b,d),(a,d),(b,neg(c))],[(1,2),(3,4)])
    ]:
        m=len(left)+4
        pairs=left+[(a,e),(b,f),(a,f),(b,neg(e))]
        target=edges+[(m-3,m-2),(m-1,m)]
        result=pf(pairs)
        det=support_det(m,set(result))
        print('m',m,'Pf',sorted(result.items()),'formal determinant',det)
        assert result=={s:-1 for s in target}
        assert len(det)==1 and list(det.values())==[2 if m==7 else 1]


    physical=[(a,c),(b,d),(a,d),(b,c),(a,e),(b,f),(a,f),(b,e)]
    result=pf(physical)
    print("simple graph", sorted(result.items()))
    assert result=={(1,2):-1,(3,4):1,(5,6):-1,(7,8):1}
