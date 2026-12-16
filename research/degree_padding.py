"""Embed Exact Matching in a graph with degree arbitrarily close to half.

Research draft · Awaiting independent review. See robust.md.
Both graph constructions preserve the entire spectrum in the even counts.
The port count m is explicit so that small examples can be explored safely.
"""

from dataclasses import dataclass

import networkx as nx

from robust_search import underlying
from general_search import perfect


@dataclass(frozen=True)
class Expansion:
    n: int
    edges: tuple
    bits: tuple
    left: frozenset | None


def expand(n, edges, left=None):
    """Use a separate path for each input edge, including parallel choices."""
    E = tuple(edges)
    H = underlying(n,E)
    if perfect(set(H),E,range(len(E))) is None:
        raise ValueError("first reject graphs with no ordinary perfect matching")
    shore = None if left is None else set(left)
    if shore is not None:
        if not shore<=set(H) or len(shore)*2!=n:
            raise ValueError("the supplied shore must contain half the vertices")
        if any((i in shore)==(j in shore) for i,j,_ in E):
            raise ValueError("input contains a same-shore edge")
    prices = [0]*n
    path_edges = []
    for i,j,w in E:
        x = len(prices)
        prices.extend((w,w))
        path_edges.extend(((i,x,w),(x,x+1,0),(x+1,j,w)))
        if shore is not None:
            shore.add(x+1 if i in shore else x)
    return Expansion(len(prices), tuple(path_edges), tuple(prices),
                     None if shore is None else frozenset(shore))


@dataclass(frozen=True)
class Padding:
    n: int
    old_n: int
    original: tuple
    edges: tuple
    gate: frozenset
    left: frozenset | None
    base: tuple

    def instance(self, t):
        return dict(n=self.n, edges=[list(e) for e in self.edges], r=2*t)

    def lift(self, ids):
        ids = tuple(ids)
        t = validate(len(self.original),self.old_n,self.original,ids)
        active = set(ids)
        out = []
        for i in range(len(self.original)):
            if i in active:
                out.extend((3*i,3*i+2))
            else:
                out.append(3*i+1)
        out.extend(self.base)
        if validate(len(self.edges),self.n,self.edges,out)!=2*t:
            raise AssertionError("cost was not doubled")
        return tuple(out)

    def recover(self, ids):
        ids = tuple(ids)
        t = validate(len(self.edges),self.n,self.edges,ids)
        if t%2 or any(i in self.gate for i in ids):
            raise ValueError("only even counts project to the original graph")
        use = set(ids)
        out = []
        for i in range(len(self.original)):
            flags = tuple(3*i+j in use for j in range(3))
            if flags == (True,False,True):
                out.append(i)
            elif flags != (False,True,False):
                raise AssertionError("inconsistent path state")
        if 2*validate(len(self.original),self.old_n,self.original,out)!=t:
            raise AssertionError("incorrect projection")
        return tuple(out)


def validate(count,n,edges,ids):
    if not all(type(i) is int and 0<=i<count for i in ids):
        raise ValueError("invalid edge index")
    points = [v for i in ids for v in edges[i][:2]]
    if len(points)!=n or set(points)!=set(range(n)):
        raise ValueError("not a perfect matching")
    return sum(edges[i][2] for i in ids)


def pad(n, edges, m, left=None):
    """Use the general construction unless a left shore is supplied."""
    if type(m) is not int or m<2:
        raise ValueError("use at least two vertices per new group")
    E = tuple(tuple(e) for e in edges)
    H = expand(n,E,left)
    out = list(H.edges)
    base,gate = [],set()
    old = range(H.n)

    def block(A,B,chosen=False):
        for i,x in enumerate(A):
            for j,y in enumerate(B):
                if i==j and chosen:
                    base.append(len(out))
                out.append((x,y,0))

    def group(k):
        return range(H.n+k*m,H.n+(k+1)*m)

    if left is None:
        S,T = group(0),group(1)
        block(S,T,True)
        for y in old:
            out.extend((v,y,H.bits[y]) for v in T)
            gate.add(len(out))
            out.append((S[0],y,1-H.bits[y]))
        order = H.n+2*m
        left_out = None
    else:
        U,V,X,Y = (group(j) for j in range(4))
        block(U,X,True)
        block(V,Y,True)
        block(V,X)
        for y in old:
            if y in H.left:
                out.extend((y,z,H.bits[y]) for z in X)
            else:
                out.extend((z,y,H.bits[y]) for z in V)
        for y in Y:
            gate.add(len(out))
            out.append((U[0],y,1))
        order = H.n+4*m
        left_out = frozenset(H.left | set(U) | set(V))
    return Padding(order,n,E,tuple(out),frozenset(gate),left_out,tuple(base))


def sizes(n, edge_count, exponent, bipartite=False):
    """An implicit bound for epsilon >= 1/exponent. No graph allocation."""
    if not all(type(i) is int and i>=0 for i in (n,edge_count,exponent)) or n%2 or not exponent:
        raise ValueError("require an even order and a positive integer exponent")
    old = n+2*edge_count
    h = old//2 if bipartite else old
    m = max(2,h**exponent)
    order = old+(4 if bipartite else 2)*m
    return dict(order=order, scale=h+2*m, degree=m,
                defect=h, twice_gap=h, exponent=exponent)
