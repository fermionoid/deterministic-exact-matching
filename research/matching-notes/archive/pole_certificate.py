"""Exact proof certificate for simultaneous cancellation on the two pole curves.

No solver, floating-point or finite-field arithmetic is needed. Pass --expand
to materialize the graph as a mate array, and check two extra field values.
"""
from itertools import combinations
from pathlib import Path
from array import array
from math import comb
import json
import sys

def check(b):
    if not b:
        raise ArithmeticError("invalid certificate")

def blocks():
    data = json.loads(Path(__file__).with_name('pole_moments.json').read_text())
    small,large = [],[]
    for name,k,out in [('pairs',2,small),('quads',4,large)]:
        for part in data[name]:
            check(len(part)==k and all(type(i)==int and i>0 and i%2==0 for i in part))
            out.extend((tuple(part),tuple(-i for i in reversed(part))))
    return small,large

def chords(a):
    return tuple(zip((a[0],) + tuple(i+1 for i in a[:-1]),tuple(a[1:]) + (a[-1]+1,)))

def coeff(sets,side):
    # Descending order, argument is the centered coordinate X.
    out = [0]*5
    for C in sets:
        p = [1]
        for e in C:
            p = [x - e[side]*y for x,y in zip(p+[0],[0]+p)]
        check(len(p)==5)
        out = [a+b for a,b in zip(out,p)]
    return out

def verify():
    sm,bg=blocks()
    check((len(sm),len(bg))==(32,496))
    ordered=sorted(sm+bg)
    last=None
    gaps=[]
    for a in ordered:
        edges=chords(a)
        check(sorted(i for e in edges for i in e)==sorted(j+x for j in a for x in (0,1)))
        for j in a:
            if last is not None:gaps.append(j-last)
            last=j
        for j,e in zip(a,edges):
            check([f for f in edges if f[0]<=j<f[1]]==[e])
        cross=sum(x<u<y<v for x,y in edges for u,v in edges)
        check(cross==len(a)-1)
        # Every proper, nonempty set of road pairs breaks a chord.
        for mask in range(1,2**len(a)-1):
            used={p+b for i,p in enumerate(a) if (mask>>i)&1 for b in (0,1)}
            check(any((x in used)!=(y in used) for x,y in edges))
    check(min(gaps)>=24)
    print("minimum separation",min(gaps),"maximum start",last,"word pairs",last+24)
    two=[chords(a)+chords(b) for a,b in combinations(sm,2)]
    one=[chords(a) for a in bg]
    for side in (0,1):
        p=coeff(two,side)
        check(p==coeff(one,side))
        print("left" if not side else "right",p)
    check(len(two)==len(one)==comb(32,2))
    print("solutions",len(two)+len(one))
    return ordered,last

def materialize(ordered,L):
    m=L+24
    switch=sorted((p+L+23 for a in ordered for p in a))
    mate=array('i',[-1])*(2*m)
    def add(i,j):
        check(i+1<j and mate[i]<0 and mate[j]<0)
        mate[i],mate[j]=j,i
    add(0,2*m-1)
    for a in ordered:
        for i,j in chords(a):add(i+L+23,j+L+23)
    lengths=[]
    begin=1
    for p in switch+[2*m-1]:
        h,r=divmod(p-begin,2)
        check(not r and h>=11)
        for i in range(h):
            u=begin+2*i
            v=begin+2*((i+1)%h)+1
            add(min(u,v),max(u,v))
        lengths.append(h)
        begin=p+2
    check(min(mate)>=0 and all(mate[mate[j]]==j for j in range(2*m)))
    print("vertices",len(mate),"fillers",len(lengths),"length range",min(lengths),max(lengths))
    return mate

def fieldcheck(ordered,L,mate,side):
    # D times F, up to a common sign. Evaluate directly from a graph scan.
    mod,z,l=1000000007,-337,6345
    spots={p+L+23 for a in ordered for p in a}
    h=0
    w={}
    for i,j in enumerate(mate):
        k=(max(i,j) if side else min(i,j))
        h=(h+(1 if j>i else -1)*pow(z-k,-1,mod))%mod
        if i in spots:w[i]=l-h
    check(h==0)
    q={2:[],4:[]}
    for a in ordered:
        r=1
        for c,(u,v) in zip(a,chords(a)):
            r=(r*w[c+L+23]*(z-(u,v)[side]-L-23))%mod
        q[len(a)].append(r)
    check((sum(a*b for a,b in combinations(q[2],2))-sum(q[4]))%mod==0)
    print("graph scan",side,"ok")

if __name__=="__main__":
    ordered,L=verify()
    if "--expand" in sys.argv:
        mate=materialize(ordered,L)
        for side in (0,1):fieldcheck(ordered,L,mate,side)
