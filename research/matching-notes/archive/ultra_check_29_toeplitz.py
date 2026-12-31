"""The first article's last example, with literal repeated entries."""
from itertools import permutations
from ultra_check_29_minor import I,X,Z,echelon
from fractions import Fraction as F


def form(V):
    H=[(0,0,1),(0,1,0),(0,2,1),(1,0,1),(1,1,1),(1,2,0)]
    d=len(V[0]);M=[{} for _ in range(8*d)]
    for B,(u,v,s) in zip(V,H):
        for t in range(3):
            x=(t+s)*2+u
            y=t*3+v
            if y==3:continue
            y-=int(y>3)
            for i,row in enumerate(B):
                for j,a in enumerate(row):
                    if a:M[d*x+i][d*y+j]=F(a)
    return M


if __name__=='__main__':
    A=form([((1,),)]*6)
    support=[s for s in permutations(range(8)) if all(j in row for j,row in zip(s,A))]
    print('structural permutations',support)
    assert len(support)==2
    assert len(echelon(A)[0])==7
    B=form([I,I,Z,I,X,I])
    order,y=echelon(B)
    assert len(order)==16
    y*=(-1)**sum(a>b for i,a in enumerate(order) for b in order[i+1:])
    print('determinant of the 16 by 16 matrix',y)
    print('support products')
    V=[((k,),) for k in (2,3,5,7,11,13)]
    A=form(V)
    for s in support:
        print(s,[int(A[i][j]) for i,j in enumerate(s)])
