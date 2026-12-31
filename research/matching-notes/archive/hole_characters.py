"""Unsigned cofactor recurrence with local character transport on an alternating path.

Vertices 0..2n on the path; edge i,i+1 red for i even. Chords
are numbered 0..m-1, form a matching and are all red.
"""
from functools import lru_cache
from operator import index
from collections import Counter

def parity(s):
    return s.bit_count() & 1

class Transfer:
    def __init__(self,n,chords,*,reduce=True):
        self.n=n=index(n)
        self.chords=tuple(tuple(map(index,g)) for g in chords)
        self.m=m=len(self.chords)
        self.dual=dual=[0]*(2*n+1)
        self.cut=cut=[0]*(2*n)
        self.mate=mate=[None]*(2*n+1)
        for j,(a,b) in enumerate(self.chords):
            assert a!=b and 0<=a<=2*n and 0<=b<=2*n and not dual[a] and not dual[b]
            dual[a]=dual[b]=1<<j
            mate[a]=b
            mate[b]=a
        p=0
        for i in range(2*n):
            p^=dual[i]
            cut[i]=p
        assert p==dual[2*n]
        self.cuts=cuts=[(1<<m)-1,0,0]
        for j,c in enumerate(cut):
            cuts[1+j%2]^=c
        self.reduce=reduce
        self.count=Counter()
        self.memo={}

    def simplify(self,v,t,k,s):
        # Every selected chord occurs once. Path-edge indicator at cut
        # j equals parity of prefix nonholes minus chord-end parity.
        rows=self.cuts
        rhs=[k%2,(t-k-((v+1)//2))%2,(self.n-t-(self.n-(v//2)))%2]
        # reference: red prefix constants are 1 for j even <v
        # blue prefix constants are 1 for j odd >=v.
        basis={}
        sign=0
        for a,b in zip(rows+[self.dual[v]],rhs+[0]):
            while a:
                h=a.bit_length()
                if h not in basis:
                    basis[h]=(a,b)
                    break
                c,d=basis[h]
                a^=c
                b^=d
            else:
                if b:return None,0
        for h in sorted(basis,reverse=True):
            if s>>(h-1)&1:
                a,b=basis[h]
                s^=a
                sign^=b
        return s,sign

    def eval(self,v,t,k,s=0):
        assert 0<=v<=2*self.n and 0<=s<1<<self.m
        if not 0<=k<=min(t,self.m) or t>self.n:return 0
        if k==0:return int(v==2*t)
        if self.reduce:
            s,h=self.simplify(v,t,k,s)
            if s is None:return 0
        else:h=0
        key=(v,t,k,s)
        if key not in self.memo:
            self.count[v,t,k]+=1
            self.memo[key]=self.transfer(v,t,k,s)
        return -self.memo[key] if h else self.memo[key]

    def transfer(self,v,t,k,s):
        # Always choose a row that moves away from the center t=v/2
        # if v even, and toward an endpoint if v odd.
        if v%2==0:
            if t==v//2 and v==0:return 0
            d=1 if t>v//2 else -1
        else:d=-1
        mid=v+d
        u=v+2*d
        w=int(min(v,mid)%2==0)
        q=t+w
        z=0
        cut=0
        side=0
        if 0<=u<=2*self.n:
            z=self.eval(u,q-(1-w),k,s)
            j=min(mid,u)
            cut=self.cut[j]
            side=(j+1-int(self.mate[mid] is not None and self.mate[mid]<=j))&1
        y=self.mate[mid]
        if y is not None:
            sig=side^parity(s&self.dual[mid])
            z+=(-1 if sig else 1)*self.eval(y,q-1,k-1,s^cut)
        return z

    def full(self,r,extra=None):
        """Close with vertex o adjacent to 0 (blue), 2n (red),
        and possibly one other path vertex (red)."""
        q=0
        for v,c in [(0,0),(2*self.n,1)]+([] if extra is None else [(extra,1)]):
            for k in range(min(r-c,self.m)+1):
                q+=self.eval(v,r-c,k)
        return q
