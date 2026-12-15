"""Exact finite checks for the two uses of noncommuting projections."""
from itertools import product
from projection_switch import Rounding,eye,plus,times,scale,project,tr,Q
from ultra_check_259_verify import parse

def four():
    # Positions of two disjoint red pairs are interleaved.
    edges=[(i,i+4,1) for i in range(4)]
    projections={}
    for a,V in enumerate([[(1,0),(0,1)],[(2,1),(1,-2)]]):
        for j,k in product(range(2),repeat=2):
            projections[a+2*j,a+2*k]=project(V[j^k])
    A=Rounding(4,edges,4,projections)
    check_paths(A,True)

def check_paths(A,all_prefix):
    by={}
    for X in product(*A.by):
        B=A.unit
        for i,e in enumerate(X):
            B=times(A.P[i,e],B)
        p=sum(x*x for row in B for x in row)/A.d
        cnt=sum(X[i]==e and X[j]==f for (i,e),(j,f) in A.conflicts)
        for t in (range(A.n+1) if all_prefix else [0]):
            mass,loss=by.get(X[:t],(Q(0),Q(0)))
            by[X[:t]]=(mass+p,loss+cnt*p)
    for X,(mass,loss) in by.items():
        assert A.expected(X)==(mass,loss/mass if mass else None)
    print('positions, conflict expectation, result',A.n,by[()][1],A.find())
    assert by[()][0]==1 and (by[()][1]<1)==all_prefix

def from259():
    T=parse()
    edges=[(u,v+6,int(j<3)) for u,v,j in T]
    P={(j,i):project(T[u,v,j]) for i,(u,v,j) in enumerate(T)}
    A=Rounding(6,edges,3,P)
    check_paths(A,False)
    # Prove the Laurent equality at the block matrix level coefficient by coefficient.
    data={(u,v,j):P[j,i] for i,(u,v,j) in enumerate(T)}
    zero=A.zero
    def add(items):
        Y=zero
        for X in items:
            Y=plus(Y,X)
        return Y
    L={(u,j):add(P for (x,y,t),P in data.items() if (x,t)==(u,j))
       for u,j in product(range(6),repeat=2)}
    R={(v,j):add(P for (x,y,t),P in data.items() if (y,t)==(v,j))
       for v,j in product(range(6),repeat=2)}
    for u,v,c in product(range(6),range(6),range(2)):
        X=add(times(R[v,j],L[u,j]) for j in range(6) if (j<3)==c)
        Y=add(P for (x,y,j),P in data.items() if (x,y,int(j<3))==(u,v,c))
        assert X==Y
    for D in (L,R):
        for i,j in product(range(6),repeat=2):
            assert add(times(D[i,k],D[j,k]) for k in range(6))==scale(A.unit,i==j)
            assert add(times(D[k,i],D[k,j]) for k in range(6))==scale(A.unit,i==j)
    print('all 72 blocks and unitarity passed')
    for g in [2,3,5,11,101]:
        real={2*i*g+j for i in range(4) for j in range(2*g-1)}
        assert sorted(set(range(8*g-1))-real)==[2*g-1,4*g-1,6*g-1]
        assert all(any((x-4*g+1)%q==0 for x in real) for q in range(1,2*g))

if __name__=='__main__':
    four()
    from259()
