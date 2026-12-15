"""Three charts of a cubic graph with a specified perfect 1-factorization.
All color vectors use the original edge ordering, not a vertex ordering.
"""
from operator import index
from three_tours import three_check

class Chart:
    def __init__(self,A,B,C):
        three_check(A,B,C)
        n=len(A)
        ia=[None]*(2*n)
        for i,(v,w) in enumerate(A):ia[v]=ia[w]=i
        def arcs(T):
            a=[None]*(2*n)
            for i,(v,w) in enumerate(T):a[v]=(i,w);a[w]=(i,v)
            return a
        b,c=map(arcs,(B,C))
        seq=[]
        v=0
        for i in range(n):
            j,w=b[v]
            k,nxt=c[w]
            seq.append((ia[v],ia[w],j,k))
            v=nxt
        assert v==0
        self.seq=seq
        self.n=n

    def project(self,x,count_c,mod=2):
        """If mod=0 use integers, returning None for a failed compatibility.
        Otherwise require gcd(n,mod)=1. No binary requirement on the input.
        """
        n=self.n
        if len(x)!=n or mod<0:raise ValueError
        x=list(map(index,x))
        count_c=index(count_c)
        s=t=0
        for l,r,_,_ in self.seq:
            s+=x[l]-x[r]
            t+=s
        d=count_c-t
        if mod:
            if s%mod:return None
            g=(d*pow(n,-1,mod))%mod
            red=lambda v:v%mod
        else:
            if s or d%n:return None
            g=d//n
            red=lambda v:v
        y,z=[None]*n,[None]*n
        for l,r,j,k in self.seq:
            y[j]=red(1-x[l]-g)
            g=red(g+x[l]-x[r])
            z[k]=g
        return y,z

    def width(self,x):
        """Returns the width of a closed alternating prefix, else None."""
        lo=hi=t=0
        for l,r,_,_ in self.seq:
            t+=x[l]
            hi=max(t,hi)
            t-=x[r]
            lo=min(t,lo)
        return hi-lo if not t else None

    def complete(self,x,counts):
        a,b,c=counts
        if any(v not in (0,1) for v in x) or sum(x)!=a or sum(counts)!=self.n:return None
        y,z=self.project(x,c)
        return (y,z) if sum(y)==b and sum(z)==c else None
