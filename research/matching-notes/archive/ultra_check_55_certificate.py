"""Exact numerical minors (all edge variables one) and the 12-vertex strict example."""
from ultra_check_55_grid import graph,edge
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
def schur(n):
    P,Z,E,N=graph(n,False)
    U=2*n
    # Form the [U,X] x [U,Y] block and eliminate its U pivot block.
    E=E|{(v,v+1) for v in range(U,N,2)}
    def entry(i,j):
        return Fraction(0 if i==j or edge(i,j) not in E else (1 if i<j else -1))
    H=[[entry(i,j) for j in list(range(U,N))+list(range(1,U,2))]
        for i in list(range(U,N))+list(range(0,U,2))]
    d=N-U;det=1
    for i in range(d):
        t=next(j for j in range(i,d) if H[j][i])
        if t!=i:H[i],H[t]=H[t],H[i];det=-det
        z=H[i][i];det*=z;H[i]=[v/z for v in H[i]]
        for j in range(i+1,N-n):
            if H[j][i]:
                a=H[j][i];H[j]=[x-a*y for x,y in zip(H[j],H[i])]
    assert det==1
    B=[[int(x) if x.denominator==1 else x for x in row[d:]] for row in H[d:]]
    assert all(abs(B[i][i])==1 and not any(B[i][i+1:]) for i in range(n))
    return B
def check3():
    M=[(i,i+1) for i in range(0,12,2)]
    non=[(0,6),(1,9),(2,7),(3,11),(4,9),(5,10),(6,10),(7,8),(8,11)]
    assert sorted(graph(3,False)[2])==non
    clique=[(0,2),(0,4),(2,4),(1,3),(1,5),(3,5)]
    X=set(range(0,6,2));Y=set(range(1,6,2))
    Q=non+clique
    E=set(M+Q)
    @lru_cache(None)
    def pm(W):
        if not W:return 1
        a=min(W)
        return sum(pm(W-{a,v}) for v in W-{a} if edge(a,v) in E)
    V=frozenset(range(12));U=V-X-Y
    assert pm(U)==1
    assert all(pm(V-set(sum(F,())))>1 for F in combinations(M,2))
    def extend(P):
        a=P[-1]
        for e in Q:
            if a not in e:continue
            b=e[0]^e[1]^a
            if b in P:continue
            if b in Y:yield P+(b,)
            if b in U and b^1 not in P:yield from extend(P+(b,b^1))
    H=[P for a in sorted(X) for P in extend((a,))]
    assert all(set(A)&set(B) for A,B in combinations(H,2))
    assert len(H)==5
    print('n=3 Schur block',schur(3),'paths',H,'F unique, tau=3, p=1')
if __name__=='__main__':
    check3()
    for n in range(2,11):schur(n)
    print('unit diagonal, triangular n=2..10')

