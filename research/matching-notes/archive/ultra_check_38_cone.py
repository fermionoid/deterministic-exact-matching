"""Test the integer monoid by independent summand subtraction and simulate compact output.
Ordinary optimization is by exact enumeration on the small graphs in this verifier.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product,combinations
from collections import Counter
import random

def forms(n,C):
    L={tuple(int(i==j) for j in range(len(C))) for i in range(len(C))}
    for a,d,s in product(range(n),range(1,n+1),(0,1)):
        S={(a+i)%n for i in range(d)}
        L.add(tuple(int(x in S and x%2==s)+int(y in S and y%2==s)-int(x in S and y in S)
                    for x,y in C))
    return sorted(L)

def pm(n,E):
    def rec(S):
        if not S:
            yield frozenset()
            return
        a=min(S)
        for i,(x,y) in enumerate(E):
            if a in (x,y) and {x,y}<=S:
                for T in rec(S-{x,y}):yield T|{i}
    return list(rec(set(range(n))))

def dot(L,x):return sum(a*b for a,b in zip(L,x))

def setup(n,C):
    m=len(C)
    E=[(i,(i+1)%n) for i in range(n)]+C
    F={}
    for M in pm(n,E):
        u=tuple(int(i+n in M) for i in range(m))
        if any(u):F[u]=M
    A=forms(n,C)
    charge={u:tuple(dot(a,u) for a in A) for u in F}
    assert all(min(L)>=0 for L in charge.values())
    rows=list(F)
    @lru_cache(None)
    def dec(x):
        if not any(x):return ()
        j=next(i for i,c in enumerate(x) if c)
        for u in rows:
            if u[j] and all(v<=w for v,w in zip(u,x)):
                remain=dec(tuple(w-v for v,w in zip(u,x)))
                if remain is not None:return (u,)+remain
        return None
    def audit(x):
        b=all(dot(a,x)>=0 for a in A)
        assert b==(dec(x)!=None),(C,x)
        return b
    def compact(x,R):
        z=tuple(map(Fraction,x))
        terms=[]
        while any(z):
            slack=[dot(a,z) for a in A]
            tight={i for i,s in enumerate(slack) if s==0}
            assert min(slack)>=0
            R.shuffle(rows)
            best=min(rows,key=lambda u:sum(charge[u][i] for i in tight))
            assert all(charge[best][i]==0 for i in tight)
            lam=min(s/c for s,c in zip(slack,charge[best]) if c>0)
            assert lam>0
            z=tuple(w-lam*v for w,v in zip(z,best))
            terms.append((best,lam))
            assert len(terms)<=m
        output=Counter()
        for u,t in terms:output[u]+=t.numerator//t.denominator
        residual=tuple(v-sum(y*u[i] for u,y in output.items()) for i,v in enumerate(x))
        assert all(0<=a<=m for a in residual)
        output.update(dec(residual) or ())
        assert all(v==sum(y*int(n+i in F[u]) for u,y in output.items()) for i,v in enumerate(x))
        return len(terms),max((t.denominator for u,t in terms),default=1),sum(residual)
    def large(R):
        weights={u:R.getrandbits(280) for u in F}
        x=tuple(sum(y*u[i] for u,y in weights.items()) for i in range(m))
        return compact(x,R)
    return audit,large,len(F)

def triangles():
    C=[(0,3),(1,3),(2,4),(2,5)]
    E=[(i,(i+1)%6) for i in range(6)]+C
    P=pm(6,E)
    H=Counter([0,4,6,7,8,9])
    X=frozenset((0,2,4));Z=frozenset((1,3,5))
    pieces=[frozenset(S) for S in [(6,1,4),(9,0,3),(7,8,5)]]
    assert all(S in P for S in pieces)
    assert sum(map(Counter,pieces),Counter())==H+Counter(Z)
    I={0,1,3}
    cut={i for i,(a,b) in enumerate(E) if (a in I)!=(b in I)}
    assert not (cut&H.keys()) and len(cut&X)==1 and len(cut&Z)==3
    print('triangles passed')

def fractional():
    C=[(1,7),(2,8),(3,9),(4,0),(1,5),(6,0)]
    E=[(i,(i+1)%10) for i in range(10)]+C
    U=(1,1,1,1,0,0)
    F={tuple(int(i+10 in M) for i in range(6)):M for M in pm(10,E)}
    assert U in F
    A=forms(10,C)
    x=(1,)*6
    assert min(Fraction(dot(a,x),dot(a,U)) for a in A if dot(a,U)>0)==Fraction(1,2)
    groups=[(0,3),(1,4),(2,5)]
    assert all(tuple(int(i in G) for i in range(6)) in F for G in groups)
    for B in (0,2**250):
        z=tuple(a+B*b for a,b in zip(x,U))
        assert min(Fraction(dot(a,z),dot(a,U)) for a in A if dot(a,U)>0)==B+Fraction(1,2)
        S=[(U,Fraction(B)+Fraction(1,2))]
        y=tuple(a-S[0][1]*b for a,b in zip(z,U))
        while any(y):
            costs=[dot(a,y) for a in A]
            assert min(costs)>=0
            best=next(u for u in F if any(u) and all(c or not dot(a,u) for a,c in zip(A,costs)))
            t=min(c/dot(a,best) for a,c in zip(A,costs) if dot(a,best)>0)
            y=tuple(c-t*v for c,v in zip(y,best))
            S.append((best,t))
        rem=tuple(c-sum(u[i]*(t.numerator//t.denominator) for u,t in S) for i,c in enumerate(z))
        audit,_,_=setup(10,C)
        assert len(S)<=6 and any(rem) and audit(rem)
        print('fractional first',B.bit_length(),'terms',len(S),'residual',rem)
def main():
    R=random.Random(382)
    triangles()
    fractional()
    for n,C,cap in [(2,[(0,1),(1,0)],6),
                    (4,[(0,2),(0,2),(1,3),(3,1),(2,3),(0,1)],4),
                    (6,[(i,j) for i,j in combinations(range(6),2) if j-i not in (1,5)],2),
                    (8,[(i,j) for i,j in combinations(range(8),2) if j-i not in (1,7)],None)]:
        audit,large,size=setup(n,C)
        if cap is not None:
            print('bounded',n,size,sum(audit(x) for x in product(range(cap+1),repeat=len(C))),
                  (cap+1)**len(C),flush=True)
        A=[large(R) for _ in range(24)]
        print('large',n,size,'max steps, denominator, residual',list(map(max,zip(*A))),flush=True)

if __name__=='__main__':main()
