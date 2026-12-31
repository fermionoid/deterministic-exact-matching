"""Exact rational checks of the varying-base example in review 277."""
from fractions import Fraction as Q
from math import comb
from random import Random


def det(M):
    M=[list(map(Q,row)) for row in M]
    v=Q(1)
    for j in range(len(M)):
        p=next((i for i in range(j,len(M)) if M[i][j]),None)
        if p is None:
            return Q(0)
        if p!=j:
            M[p],M[j]=M[j],M[p]
            v=-v
        v*=M[j][j]
        for i in range(j+1,len(M)):
            d=M[i][j]/M[j][j]
            M[i]=[x-d*y for x,y in zip(M[i],M[j])]
    return v


def cramer_rows(P):
    M=[[1]+row[1:] for row in P]
    n=len(P)
    for j in range(1,n):
        w=[row[j]**2-row[0]**2 for row in P]
        nums=[det([row[:l]+[b]+row[l+1:] for row,b in zip(M,w)]) for l in range(n)]
        yield nums, w


def run(n):
    rand=Random(277+n)
    P=[[rand.randrange(-20,21) for _ in range(n)] for _ in range(n)]
    M=[[1]+row[1:] for row in P]
    d=det(M)
    assert d
    for nums,w in cramer_rows(P):
        assert [sum(x*b for x,b in zip(row,nums)) for row in M]==[d*y for y in w]
    genus=sum(comb(n-1,i)*(i-1) for i in range(2,n))
    assert genus==1+(n-3)*2**(n-2)
    # Cubic forward differences of every numerator when one coordinate moves.
    for j in range(n):
        seq=[]
        for a in range(4):
            T=[row[:] for row in P]
            T[0][j]+=a
            seq.append([x for nums,_ in cramer_rows(T) for x in nums])
        assert all(d3-3*d2+3*d1-d0==0 for d0,d1,d2,d3 in zip(*seq))
    print(n,genus,n*(n-1))


if __name__=="__main__":
    for n in range(3,9):
        run(n)

