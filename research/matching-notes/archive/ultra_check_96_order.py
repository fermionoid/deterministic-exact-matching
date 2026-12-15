"""Distinguished edge order types for projections 1->2->1.
No nesting is imposed between sets from distinct rounds.
"""
from itertools import product,permutations
from fractions import Fraction as Fr
from math import comb
from collections import Counter

def member_options(V,gate,inside,forbid=()):
    free=tuple(sorted(set(V)-{gate,inside}-set(forbid)))
    if gate==inside or inside in forbid:
        return
    for bits in product((0,1),repeat=len(free)):
        yield frozenset([inside]+[x for x,b in zip(free,bits) if b])

def normal(order,gate,inside):
    # Project a path down to the distinguished F-edges only.
    # Gate plus internal F-edges form an interval; gate direction
    # relative to its set says whether it is the first or last.
    J=sorted(order.index(v) for v in inside|{gate})
    if J[-1]-J[0]+1!=len(J):return 0
    if order[J[0]]==gate:return 1
    if order[J[-1]]==gate:return -1
    return 0

def relative(q,r,gate,inside,direction):
    return normal(q,gate,inside)*normal(r,gate,inside)==direction

def check():
    s=Counter()
    # After the first two projections, g and h are distinct. e may be
    # g, h, or different from both. The earlier marked set, if used,
    # has gate g used in agreement. The later gate h is used in opposition.
    g,h=0,1
    for e in (g,h,2):
        V=set((e,g,h))
        for q,r in product(permutations(V),repeat=2):
            for B in member_options(V,h,g):
                if not relative(q,r,h,B,-1):continue
                s["candidate B"]+=1
                for C in ([None] if e==g else member_options(V,g,e)):
                    if C is not None and not relative(q,r,g,C,1):continue
                    s["supported B and C"]+=1
                    assert e in B
                    if e!=g:
                        assert h not in C
                        s["nonidentity transfer"]+=1
    # Last two gates. Do not assume h is between g,l or that g!=l.
    # Cprime is allowed to share a gate with an earlier set.
    for l in (g,2):
        V=set((g,h,l))
        for q,r in product(permutations(V),repeat=2):
            for B in member_options(V,h,g):
                if not relative(q,r,h,B,-1):continue
                for Cprime in member_options(V,l,h):
                    if not relative(q,r,l,Cprime,1):continue
                    s["without exclusion"]+=1
                    assert g in Cprime # impossible for a previous projection value
                    if g not in Cprime:s["final survivor"]+=1
    assert s["nonidentity transfer"] and s["without exclusion"] and not s["final survivor"]
    return s

def constants(D):
    M=20**4
    r=2*D+1
    alpha=Fr(1,1+comb(r,3))
    rho=alpha/(100*M)
    delta=rho/100
    A=40*D/delta
    eta=delta/(10**5*A)
    assert 130*A*eta<alpha/2
    assert 3*M*(2*rho+eta)<alpha/2
    assert rho-20*eta>12*delta
    assert 2*6*D/delta<A
    assert 2*D+comb(r,3)*alpha<r
    return eta
if __name__=="__main__":
    print(check())
    for D in list(range(1,1001))+[2**128+5,10**400]:
        constants(D)
    print("eta_*(D=1)",constants(1))

