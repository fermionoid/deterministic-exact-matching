"""Encode general Exact Matching by a permutation of order 3 on one odd cycle.
Works with original label names while building, then outputs positions along that cycle.
"""
from dataclasses import dataclass
from operator import index
from odd_permutation import reduce_graph, paths, edge

def wire(h, U, V, t):
    """Close path forests U,V in sheet 0 of A,pA.  Labels are tuples (sheet,slot).
    All long paths protecting the old part from short alternating walks are implicit.
    """
    h,t = index(h),index(t)
    if h < 1 or t < 0:
        raise ValueError("positive core size and nonnegative budget required")
    packs = [paths(h, U), paths(h, ()), paths(h, V)]
    step = 16*(t+2)
    H = step*sum(map(len, packs))
    order, used = [], 0
    for a, pack in enumerate(packs):
        start = used*step
        used += len(pack)
        off = 3*a
        def ev(i):
            return (a,h+2*(i%H))
        def od(i):
            return (a,h+2*(i%H)+1)
        order.append(ev(start))
        for delta in range(1,H):
            i=start+delta
            order.append(od(i+off))
            if delta%step==0 and delta//step<len(pack):
                order.extend((a,v) for v in pack[delta//step])
            order.append(ev(i))
        order.append(od(start+off))
        order.extend((a,v) for v in pack[0])
    return tuple(order)

def shift(order):
    idx = {v:i for i,v in enumerate(order)}
    return tuple(idx[(a+1)%3,u] for a,u in order)

def apply(p, x):
    """N^{-1} P N x, where (Nx)_i=x_{i-1}+x_i, and P e_i=e_{p[i]}."""
    x=tuple(map(index, x))
    n=len(p)
    if n%2==0 or len(x)!=n:raise ValueError("odd order and matching dimensions required")
    b=[0]*n
    for i,j in enumerate(p):
        b[j]=x[i-1]+x[i]
    s=b[0]+sum(b[1::2])-sum(b[2::2])
    assert s%2==0
    y=[s//2]
    for j in range(1,n):
        y.append(b[j]-y[-1])
    assert y[-1]+y[0]==b[0]
    return tuple(y)

def selected(p, X):
    """Check edge subset X, recover the second set of cycle edge indices."""
    n=len(p)
    S=tuple(map(index, X))
    if len(S)!=len(set(S)) or any(i<0 or i>=n for i in S):raise ValueError("bad subset")
    x=[0]*n
    for i in S:x[i]=1
    y=apply(p,x)
    if set(y)-{0,1}: raise ValueError("not a cube vertex")
    return tuple(i for i,v in enumerate(y) if v)

@dataclass(frozen=True)
class Cube:
    reduction: object
    order: tuple
    p: tuple
    d: int
    def lift(self, original):
        # x uses the edges of pA. Its image y uses A.
        R=self.reduction
        I=R.instance
        if R.trivial:
            if tuple(original) or I.target: raise ValueError("not a solution")
            indices=(0,)
        else:
            idx={x:i for i,x in enumerate(R.original_ids)}
            indices=tuple(idx[index(j)] for j in original)
        T=I.lift_core(indices)
        idx={v:i for i,v in enumerate(self.order)}
        painted={edge(idx[0,u],idx[0,v]) for u,v in I.B if u in T and v in T}
        res=tuple(i for i,j in enumerate(self.p) if edge(j,self.p[(i+1)%len(self.p)]) in painted)
        assert len(res)==self.d
        return res
    def recover(self, X):
        X=tuple(X)
        if len(X)!=self.d: raise ValueError("wrong weight")
        Y=selected(self.p,X)
        n=len(self.p)
        R=self.reduction
        pairs=[]
        for i in Y:
            a,u=self.order[i]
            b,v=self.order[(i+1)%n]
            assert a==b==0 and max(u,v)<R.instance.h
            pairs.append(edge(u,v))
        J=R.instance.recover(pairs)
        return () if R.trivial else tuple(R.original_ids[j] for j in J)

def build(n, edges, r):
    R=reduce_graph(n, edges, r)
    I=R.instance
    order=wire(I.h,I.A,I.B,I.t)
    return Cube(R, order, shift(order), I.t//2)
