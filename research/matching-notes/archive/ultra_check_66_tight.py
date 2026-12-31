"""Realize matrices and enumerate actual size-d subsets. Coordinates LSB first."""
from itertools import combinations
from collections import Counter
from ultra_check_66_pair import total, span, affine, matrix_solve, validate


def case(name, N, a):
    d=len(N)
    V=[1<<j for j in range(d-1)]+[(1<<(d-1))-1]
    t=1<<(d-1)
    U=[(t if j>=a else 0)^total(V[i] for i in range(d) if N[i]>>j&1)
       for j in range(d)]
    X=[v for u,x in zip(U,V) for v in (u,u^x)]
    y=t^total(U)
    assert affine(X)==d and not total(X) and len(span(V))==1<<(d-1)
    pairs=[(2*i,2*i+1) for i in range(d)]
    ans=matrix_solve(X,pairs,U,span(V),t)
    validate(X,d,y,ans)
    outside=Counter()
    for I in combinations(range(2*d),d):
        if total(X[i] for i in I)==y:
            flags=tuple(int((u in I)==(v in I)) for u,v in pairs)
            outside[sum(flags)] += 1
    assert min(outside)==6
    print(name,"columns",X,"distinct",len(set(X)),"target",y,
          "number by defect",dict(outside),"selected indices",ans)
    # The complementary solution flips all bits in the I equations.
    assert total(X[i] for i in range(2*d) if i not in ans)==y
    return X,y


def alternate(X,y):
    d=len(X)//2
    # New pairs must cross the cut defined by the known solution.
    A=next(I for I in combinations(range(2*d),d) if total(X[i] for i in I)==y)
    B=[j for j in range(2*d) if j not in A]
    from itertools import permutations
    for J in permutations(B):
        if len(span([X[i]^X[j] for i,j in zip(A,J)]))==1<<(d-1):
            print("other pairing",list(zip(A,J)))
            return
    raise AssertionError("no pairing")


if __name__=="__main__":
    draft=(2,25,1,0,0,0)
    simpler=(2,4,1,0,0,0)
    assert draft[1]^((1<<5)-1-2)==simpler[1]
    case("draft",draft,5)
    case("cycle",simpler,5)
    x,y=case("single collision",(0,0,8,16,4,0),5)
    assert len(set(x))==11
    alternate(x,y)
    x,y=case("distinct",(2,4,1,16,32,8,0,0),7)
    assert len(set(x))==16
    alternate(x,y)
    # The d=2 ambiguity if (1) is read for a particular choice of columns.
    assert (0^1)==(2^3)==1
