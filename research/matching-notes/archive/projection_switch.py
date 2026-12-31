"""Exact conditional rounding for supplied rational projection data.
Keys are (slot, edge_id), zero projectors can be omitted. See projection_switch.md.
"""
from fractions import Fraction as Q
from operator import index
from itertools import combinations

def eye(n):
    return tuple(tuple(Q(int(i==j)) for j in range(n)) for i in range(n))

def transpose(x):
    return tuple(zip(*x))

def plus(x,y):
    return tuple(tuple(a+b for a,b in zip(u,v)) for u,v in zip(x,y))

def times(x,y):
    return tuple(tuple(sum(a*b for a,b in zip(u,v)) for v in transpose(y)) for u in x)

def tr(x):
    return sum(r[i] for i,r in enumerate(x))

def scale(x,t):
    return tuple(tuple(a*t for a in r) for r in x)

def project(v):
    return tuple(tuple(Q(a*b,sum(c*c for c in v)) for b in v) for a in v)

class Rounding:
    def __init__(self,n,edges,r,projections):
        self.n=n=index(n)
        self.edges=edges=[tuple(map(index,e)) for e in edges]
        self.r=r=index(r)
        if not n>0 or not 0<=r<=n or not projections:
            raise ValueError("nonempty instance and projection data required")
        if not all(0<=u<2*n and 0<=v<2*n and u!=v and c in [0,1] for u,v,c in edges):
            raise ValueError("check edge list")
        self.d=d=len(next(iter(projections.values())))
        self.unit=eye(d)
        self.zero=scale(self.unit,Q(0))
        self.P={}
        self.by=[[] for _ in range(n)]
        vertex=[self.zero for _ in range(2*n)]
        position=[self.zero for _ in range(n)]
        if d<1:
            raise ValueError("zero dimension")
        for (i,e),A in projections.items():
            if not (0<=i<n and 0<=e<len(edges) and (i<r)==edges[e][2]):
                raise ValueError("position or color mismatch")
            A=tuple(tuple(map(Q,row)) for row in A)
            if (len(A)!=d or any(len(row)!=d for row in A) or
                transpose(A)!=A or times(A,A)!=A):
                raise ValueError("expected a rational orthogonal projection")
            if not tr(A):
                continue
            self.P[i,e]=A
            self.by[i].append(e)
            position[i]=plus(position[i],A)
            for u in edges[e][:2]:
                vertex[u]=plus(vertex[u],A)
        if any(A!=self.unit for A in vertex+position):
            raise ValueError("projections do not resolve the identity")
        self.conflicts=[(a,b) for a,b in combinations(sorted(self.P),2)
                        if a[0]!=b[0] and set(edges[a[1]][:2]) & set(edges[b[1]][:2])]

    def expected(self,prefix=()):
        """Return probability of prefix and conditional expected number of conflicts.
        Group terms by their first position to avoid recomputing all prefixes.
        """
        k=len(prefix)
        def step(X,i,chosen=None):
            Y=self.zero
            if i<k:
                if chosen is not None and prefix[i]!=chosen:
                    return Y
                chosen=prefix[i]
            for e in (self.by[i] if chosen is None else [chosen]):
                P=self.P[i,e]
                Y=plus(Y,times(P,times(X,P)))
            return Y
        pre=[self.unit]
        for i in range(self.n):
            pre.append(step(pre[-1],i))
        mass=tr(pre[-1])
        if not mass:
            return Q(0),None
        # Dual effect of later fixed prefix positions, conditioned on having
        # selected the two required events. Unobserved steps are self-adjoint.
        post=[self.unit]*(self.n+1)
        for i in reversed(range(k)):
            post[i]=step(post[i+1],i)
        val=Q(0)
        for (i,e),(j,f) in self.conflicts:
            X=step(pre[i],i,e)
            for t in range(i+1,j):
                X=step(X,t)
            X=step(X,j,f)
            val+=tr(times(X,post[j+1]))
        return Q(mass)/self.d,val/mass

    def find(self):
        """A failure only means the sufficient condition was not met."""
        _,bound=self.expected()
        if bound>=1:
            return None
        prefix=[]
        for i in range(self.n):
            for e in self.by[i]:
                mass,val=self.expected(prefix+[e])
                if mass and val<=bound:
                    prefix.append(e)
                    bound=val
                    break
            else:
                raise ArithmeticError("inconsistent conditional expectation")
        assert not bound
        assert sorted(x for e in prefix for x in self.edges[e][:2])==list(range(2*self.n))
        assert sum(self.edges[e][2] for e in prefix)==self.r
        return prefix
