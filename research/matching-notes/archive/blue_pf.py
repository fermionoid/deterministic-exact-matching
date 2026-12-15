"""Exact coefficient extraction for blue_width.md, without interpolation.

Terms have keys (set of used slots, score, exponent modulo p). Slot
generators commute and square to zero. Uses integer arithmetic throughout.
"""
from collections import defaultdict


class WidthExceeded(Exception):
    pass


class Sparse(dict):
    """Optional exact exponent arithmetic, with a fixed support limit."""
    def __setitem__(self,key,val):
        if key not in self and len(self)>=8192:
            raise WidthExceeded
        super().__setitem__(key,val)


def acc(out,f,c=1):
    for key,val in f.items():
        a=out.get(key,0)+c*val
        if a:
            out[key]=a
        else:
            out.pop(key,None)


def muladd(out,f,g,p,c=1):
    for (a,i,r),u in f.items():
        for (b,j,s),v in g.items():
            if a&b: continue
            key=(a|b,i+j,(r+s)%p if p else r+s)
            h=out.get(key,0)+u*v*c
            if h: out[key]=h
            else: out.pop(key,None)


def pf(order,entries,p):
    """Upper-triangular input (u,v,term_table). Return the Pfaffian."""
    if order%2:
        return {}
    # C=J^{-1}A, J made of adjacent [[0,1],[-1,0]] blocks.
    factory=dict if p else Sparse
    C=[defaultdict(factory) for _ in range(order)]
    for a,b,f in entries:
        if a>b:
            a,b=b,a
        assert a<b and p>=0
        acc(C[a^1][b],f,-1 if a&1 else 1)
        acc(C[b^1][a],f,1 if b&1 else -1)
    one={(0,0,0):1}
    g=[one]
    traces=[None]
    W=C
    # 2 t g'(t) = g(t) sum_{i>=1} (-1)^{i-1} tr(C^i) t^i
    for k in range(1,order//2+1):
        tr=factory()
        for i,R in enumerate(W):
            acc(tr,R.get(i,{}))
        traces.append(tr)
        if k<order//2:
            P=[]
            for row in W:
                t=defaultdict(factory)
                for a,s in row.items():
                    for b,f in C[a].items():
                        muladd(t[b],s,f,p)
                P.append({j:f for j,f in t.items() if f})
            W=P
        d=factory()
        for j in range(1,k+1):
            muladd(d,g[k-j],traces[j],p,1 if j%2 else -1)
        for key,v in d.items():
            q,r=divmod(v,2*k)
            if r: raise ArithmeticError("nonintegral Pfaffian coefficient")
            d[key]=q
        g.append(d)
    return g[-1]


def primes():
    yield 2
    a=[]
    p=3
    while True:
        for q in a:
            if q*q>p:
                break
            if p%q==0:
                break
        if not a or q*q>p:
            a.append(p)
            yield p
        p+=2
