"""Polynomial checks over the Laurent integer ring and tests of boundary cases."""
from itertools import permutations,product
from collections import Counter
from functools import reduce
from operator import mul

# Sparse integer Laurent polynomials. Only monomials of coefficient +/-1 inverted.
class P:
    def __init__(self,x):
        if type(x) is P:
            self.d=x.d
        elif type(x) is str:
            self.d={((x,1),):1}
        elif type(x) is dict:
            self.d={m:t for m,t in x.items() if t}
        else:
            self.d={():x} if x else {}
    def __add__(self,x):
        d=self.d.copy()
        for m,t in P(x).d.items():
            d[m]=d.get(m,0)+t
        return P(d)
    __radd__=__add__
    def __mul__(self,x):
        d=Counter()
        for a,t in self.d.items():
            for b,u in P(x).d.items():
                c=Counter(dict(a))
                c.update(dict(b))
                d[tuple(sorted((j,k) for j,k in c.items() if k))]+=t*u
        return P(dict(d))
    __rmul__=__mul__
    def __neg__(self):return (-1)*self
    def __sub__(self,x):return self+(-P(x))
    def __rsub__(self,x):return P(x)+(-self)
    def __eq__(self,x):return self.d==P(x).d
    def inv(self):
        ((m,t),)=self.d.items()
        assert abs(t)==1
        return P({tuple((j,-k) for j,k in m):t})

def det(rows):
    n=len(rows)
    return sum((-1)**sum(s[i]>s[j] for i in range(n) for j in range(i+1,n))
               *reduce(mul,(row[s[i]] for i,row in enumerate(rows)),1)
               for s in permutations(range(n)))
def multiply(D,B,scalar):
    for i,row in enumerate(D):
        for j,col in enumerate(zip(*B)):
            assert sum(a*b for a,b in zip(row,col))==(scalar if i==j else 0)

def F(b,d,e,f,x,y):
    return 1-e*f+d*b*f-b*x-d*y+e*x*y

def identities():
    b,d,e,f,x,y,X,Y,a,E,c,g,h,k=map(P,'bdefxyXYaEcghk')
    assert det([[1,a,x],[a.inv(),1,X],[y,Y,1]])==-(x-a*X)*(y-a.inv()*Y)
    assert det([[1,1+g,1+k],[1,1,1+h],[1,1,1]])==g*h
    C=[[0,g,0],[0,0,h],[k,0,0]]
    Ci=[[0,0,k.inv()],[g.inv(),0,0],[0,h.inv(),0]]
    D=[[1]*4]+[[1]+[1+t for t in row] for row in C]
    B=[[1+sum(map(sum,Ci))]+[-sum(row) for row in zip(*Ci)]]+[[-sum(row)]+row for row in Ci]
    multiply(D,B,1)
    assert det([[1,x,d],[b,1,e],[y,f,1]])==F(b,d,e,f,x,y)
    assert F(b,d,b*d,f,x,y)==(1-b*x)*(1-d*y)
    assert F(b,d,e,e.inv(),x,y)==e*(x-d*e.inv())*(y-b*e.inv())
    assert e*F(b,d,e,f,0,0)-b*d==(e-b*d)*(1-e*f)
    r=E.inv()
    assert F(b,d,E,f,d*r,b*r)==(1-b*d*r)*(1-E*f)
    assert F(b,d,e,r,d*r,b*r)==(1-b*d*r)*(1-e*r)
    D=[[1,1,c.inv(),1,1],[c,1,1,1,1],[c,c,1,c,1],[1,1,1,1,1],[c,1,1,c,1]]
    B=[[0,1,0,-1,0],[0,0,1,0,-1],[-c,0,0,c,0],[0,-1,0,0,1],[c,0,-1,0,0]]
    multiply(D,B,c-1)
    multiply(B,D,c-1)
    assert det(D)==(c-1)*(c-1)*(c-1)*(c-1)*c.inv()
    # Abstract positive 4x4 obstruction to dropping inverse support comparability.
    from fractions import Fraction
    from itertools import combinations
    U=[[1,1,1,1],[1,1,3,1],[1,1,1,3],[1,Fraction(1,2),1,1]]
    assert det(U)==-2
    assert all(det([[U[i][j] for j in I] for i in I])==0 for I in combinations(range(4),3))
    print('exact identities verified, det(D) terms',det(D).d)
    for side in (B,list(zip(*B))):
        supp=[frozenset(j for j,t in enumerate(row) if not P(t)==0) for row in side]
        assert len(set(supp))==5 and all(len(z)==2 for z in supp)

def fields():
    count=Counter()
    for p in (2,3,5,7):
        for b,d,e,f in product(range(p),repeat=4):
            pairs={(x,y) for x,y in product(range(p),repeat=2) if F(b,d,e,f,x,y)%p==0}
            nx=len({x for x,y in pairs})
            ny=len({y for x,y in pairs})
            z=int(not b)+int(not d)
            if (e-b*d)%p==0:
                if not b*d: assert min(nx,ny)<=1
                typ='A'
            elif (e*f-1)%p==0:
                typ='B'
                assert all((e*x-d)*(e*y-b)%p==0 for x,y in pairs)
            else:
                typ='C'
                assert nx==ny==len(pairs)
            count[typ,z]+=1
    print('cases by branch, number of zero entries among b,d:',dict(count))

def shrinking_domain(n=6):
    # Independent restricted square submatrices need not keep nonconstancy.
    X=[[int(i==j) if j else 1+int(i==1) for j in range(n)] for i in range(n)]
    Y=[[int(i==j) if i!=1 else 1 for j in range(n)] for i in range(n)]
    for A in (X,Y):
        for m in range(1,1<<n):
            I=[i for i in range(n) if m>>i&1]
            assert det([[A[i][j] for j in I] for i in I])==1
    assert len({r[0] for r in X})==2 and len(set(Y[1]))==1
    assert len({X[i][0] for i in range(n) if i!=1})==1
    print('nonconstant column becomes constant when the other matrix loses a constant row')

if __name__=='__main__':
    identities()
    fields()
    shrinking_domain()
