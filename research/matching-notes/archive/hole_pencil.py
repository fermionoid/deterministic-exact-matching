"""Simultaneous distinct representatives for near-matching levels and steps.

See hole_pencil.md. Requires networkx for ordinary weighted matchings.
All algebra uses integers. An edge id is its index in the input sequence.
"""
from collections import Counter
from math import gcd
from one_hit import coefficient,pfaffian
from one_forbidden_hole import Solver


def rank(rows):
    """Rational row rank. Reduce each updated integer row to primitive form."""
    piv={}
    for row in rows:
        r=list(row)
        for i in range(len(r)):
            if not r[i]:continue
            if i not in piv:
                piv[i]=r
                break
            a,b=r[i],piv[i][i]
            c=gcd(a,b)
            a//=c;b//=c
            S=piv[i]
            g=0
            for j in range(i,len(r)):
                r[j]=b*r[j]-a*S[j]
                g=gcd(g,r[j])
            if g>1:
                for j in range(i+1,len(r)):r[j]//=g
    return len(piv)


def squarefree(g):
    d=len(g)-1
    if not g[0] or not g[-1]:return False
    if d<=1:return True
    g=list(g)
    der=[j*g[j] for j in range(1,len(g))]
    rows=[[0]*i+g+[0]*(d-2-i) for i in range(d-1)]
    rows+=[[0]*i+der+[0]*(d-1-i) for i in range(d)]
    return rank(rows)==2*d-1


def system_of_reps(rows):
    """A row index for each column. Augment using a breadth-first search."""
    if not rows:return []
    taken={}
    assignment={}
    for start in range(len(rows[0])):
        queue=[start]
        reached={start}
        prev={}
        for i in queue:
            done=False
            for v,A in enumerate(rows):
                if not A[i] or v in prev:continue
                prev[v]=i
                if v not in taken:
                    while True:
                        col=prev[v]
                        old=assignment.get(col)
                        assignment[col]=v
                        taken[v]=col
                        if old is None:break
                        v=old
                    done=True
                    break
                if taken[v] not in reached:
                    reached.add(taken[v])
                    queue.append(taken[v])
            if done:break
        else:raise AssertionError("no distinct representatives")
    return [assignment[i] for i in range(len(assignment))]


class Pencil(Solver):
    def __init__(self,n,E):
        super().__init__(n,E)
        if not n%2:raise ValueError("odd order required")
        if self.split(self.V)[1]:raise ValueError("exposable vertices must dominate")
        self.n=n
        self.N=n//2
        self.D=sorted(v for v in self.V if self.pm(self.V-{v}) is not None)
        self.lo={v:self.value(self.pm(self.V-{v})) for v in self.D}
        self.hi={v:self.value(self.pm(self.V-{v},True)) for v in self.D}
        self.a=min(self.lo.values())
        self.b=max(self.hi.values())
        self.count=Counter()

    def matrix(self,x):
        bits=3+self.N*(1+sum(abs(t) for t in x)).bit_length()
        A=[[0]*self.n for i in self.V]
        for (u,v,c),t in zip(self.E,x):
            if u>v:u,v=v,u
            A[u][v]+=t<<(bits*c)
            A[v][u]=-A[u][v]
        return bits,A

    def minor(self,V,A):
        U=sorted(V)
        return pfaffian([[A[u][v] for v in U] for u in U])

    def evaluate(self,x,required):
        """Reject immediately on losing a required endpoint or simple roots."""
        self.count["evaluations"]+=1
        bits,A=self.matrix(x)
        P=[[0]*(self.b-self.a+1) for _ in self.V]
        for v in required:
            val=self.minor(self.V-{v},A)
            if v%2:val=-val
            row=[coefficient(val,i,bits) for i in range(self.a,self.b+1)]
            if not squarefree(row[self.lo[v]-self.a:self.hi[v]-self.a+1]):
                return None
            P[v]=row
        return P

    def fixture(self,v):
        low=self.pm(self.V-{v})
        high=self.pm(self.V-{v},True)
        x=[int(i in low) for i in range(len(self.E))]
        j=0
        for C in self.cycles(low,high):
            inc=self.value(C&high)-self.value(C&low)
            assert inc>=0
            if not inc:continue
            j+=1
            for e in C&high:x[e]=1
            x[min(C&high)]=1<<(inc*j)
        return x

    def specialize(self):
        limit=self.n*(2*self.N+2)*self.N
        x=[0]*len(self.E)
        done=[]
        for v in self.D:
            y=self.fixture(v)
            done.append(v)
            for step in range(limit+1):
                z=[i+step*(j-i) for i,j in zip(x,y)]
                P=self.evaluate(z,done)
                if P is not None:
                    x=z
                    break
            else:raise AssertionError("failed to merge")
        rho=rank(P)
        self.count["initial_defect"]=self.b-self.a+1-rho
        while rho<self.b-self.a+1:
            def improve():
                for step in range(1,limit+self.N+2):
                    for e,(_,_,c) in enumerate(self.E):
                        if not c or not x[e]:continue
                        z=x.copy()
                        z[e]+=step
                        U=self.evaluate(z,self.D)
                        if U is not None and rank(U)>rho:
                            return z,U
                raise AssertionError("failed to lower common degree")
            x,P=improve()
            rho=rank(P)
            self.count["improvements"]+=1
        return x,P

    def combined(self,x,P):
        C=[row+[0]*(self.b-self.a) for row in P]
        for e,(u,v,c) in enumerate(self.E):
            if c:continue
            if u>v:u,v=v,u
            for i in range(1,self.b-self.a+1):
                j=self.b-self.a+i
                C[u][j]+=x[e]*P[v][i]
                C[v][j]-=x[e]*P[u][i]
        assert rank(C)==2*(self.b-self.a)+1
        return C

    def extract(self,x,reps):
        bits,A=self.matrix(x)
        E=self.E
        def nonzero(V,t):
            return 0<=t<=len(V)//2 and coefficient(self.minor(V,A),t,bits)!=0
        def recover(V,t):
            M=set()
            while V:
                u=min(V)
                for i,(l,r,c) in enumerate(E):
                    if u not in (l,r) or not x[i]:continue
                    v=l^r^u
                    if v in V and nonzero(V-{u,v},t-c):
                        M.add(i)
                        V=V-{u,v}
                        t-=c
                        break
                else:raise AssertionError("nonzero coefficient not recovered")
            assert t==0
            return frozenset(M)
        def center(j,t):
            blue=[i for i,(u,v,c) in enumerate(E) if j in (u,v) and not c and x[i]]
            red=[i for i,(u,v,c) in enumerate(E) if j in (u,v) and c and x[i]]
            for e in blue:
                v=self.other(e,j)
                for f in red:
                    w=self.other(f,j)
                    R=self.V-{v,j,w}
                    if v!=w and nonzero(R,t-1):
                        M=recover(R,t-1)
                        return j,M|{f},M|{e}
            raise AssertionError("no blue-red transition at representative")
        holes={}
        steps={}
        for t in range(self.a,self.b+1):
            v=reps[t-self.a]
            holes[t]=(v,recover(self.V-{v},t))
            if t>self.a:steps[t]=center(reps[self.b-self.a+t-self.a],t)
        return holes,steps

    def solve(self):
        x,P=self.specialize()
        C=self.combined(x,P)
        return self.extract(x,system_of_reps(C))


def representatives(n,edges):
    """Return levels {t: (hole,M)} and steps {t: (center,M_at_t,M_at_t_minus_1)}."""
    return Pencil(n,edges).solve()
