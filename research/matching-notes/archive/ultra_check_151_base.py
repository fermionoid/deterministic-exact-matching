"""Threshold boundaries, coincident lifts and fallback under exact probabilities."""
from collections import Counter
from fractions import Fraction
import odd_joins as o

def same_lifts():
    # Pairs of disjoint physical 15-cycles on the same vertices. When either
    # mask is projected, the other cycle contracts it to loops. Choose the
    # basis so the first representative lifts to the same parallel two-cycle.
    E=[];C=[];B=[]
    for i in range(4):
        z=len(E)
        ring=[(15*i+j,15*i+(j+1)%15) for j in range(15)]
        E.extend(ring+ring)
        C.extend([32767<<z,32767<<(z+15)])
        B.extend([(1<<(j+z))|(1<<(j+z+15)) for j in range(15)])
        B.append(32767<<z)
    M=(1<<len(E))-1
    W=(1,)*len(E)
    P=[o.two_flips(m,E,B) for m in C]
    assert all(u==v for u,v in P) and all(P[j]==P[j+1] for j in (0,2,4,6))
    BB,k=o.protecting_basis(C[:5],E,B)
    assert len(BB)-k==3
    x=o.good_base(C,0,tuple(B),M,W,3,E)
    assert sum((m&x).bit_count()%3!=0 for m in C)>=2
    for t in range(3):
        y=o.flip(C,x,W,t,3)
        Y=0
        for i,(u,v) in enumerate(E):
            if y>>i&1:Y^=(1<<u)^(1<<v)
        assert Y==0 and y.bit_count()%3==t
    print('five protected masks: suffix dimension',len(BB)-k,'all residues passed')

def mixed(cheap,width):
    # Each four-cycle is a cut with success probability 1/4. The other
    # cycles have a zero-cost parallel copy of each edge. Their projections
    # are free cubes. C is a supplied legal packing, not the greedy order.
    C=[];E=[];B=[];W=[];M=0;v=0
    for j in range(16):
        z=len(E)
        a=4 if j<cheap else width
        m=((1<<a)-1)<<z
        C.append(m)
        M|=m
        ring=[(v+i,v+(i+1)%a) for i in range(a)]
        E.extend(ring)
        if j<cheap:
            W.extend([1,1,4,4])
            E.extend([(v,v+2),(v+1,v+3)])
            W.extend([0,0])
            B.extend([w<<z for w in (19,38,15)])
        else:
            W.extend(([1,4]*(a//2)) if a%2==0 else [1]*a)
            E.extend(ring)
            W.extend([0]*a)
            B.extend([(1<<(z+i))|(1<<(z+a+i)) for i in range(a)])
            B.append(m)
        v+=a
    assert len(B)==len(E)-v+16
    for b in B:
        y=0
        for i in o.bits(b):
            u,w=E[i]
            y^=(1<<u)^(1<<w)
        assert not y
    assert all(o.unit_probability(c,0,B,W,5)==Fraction(1,4) for c in C[:cheap])
    counts=Counter();events=[]
    prob=o.unit_probability
    protect=o.protecting_basis
    def count(m,z,b,w,p):
        counts[m.bit_count(),len(b)==len(B)]+=1
        return prob(m,z,b,w,p)
    def record(P,E,B):
        BB,s=protect(P,E,B)
        events.append((len(P),len(BB)-s))
        return BB,s
    try:
        o.unit_probability=count
        o.protecting_basis=record
        x=o.good_base(C,0,tuple(B),M,tuple(W),5,E)
    finally:
        o.unit_probability=prob
        o.protecting_basis=protect
    assert sum(o.change(m,x,W)%5!=0 for m in C)>=4
    if width==14:
        assert not events and counts[14,True]>0
    if width==15 and cheap==5:
        assert events==[(8,8)] and counts[15,True]==0
    if width==15 and cheap==4:
        assert counts[15,True]==1 and events and events[0][0]<=8
    for t in range(5):
        z=o.flip(C,x,W,t,5)
        y=cost=0
        for i in o.bits(z):
            u,w=E[i]
            y^=(1<<u)^(1<<w)
            cost+=W[i]
        assert y==0 and cost%5==t
    print('cheap,width',cheap,width,'protected',events,'full-width probs',counts[width,True])

if __name__=='__main__':
    same_lifts()
    for a,b in [(5,15),(4,15),(5,14)]:
        mixed(a,b)
