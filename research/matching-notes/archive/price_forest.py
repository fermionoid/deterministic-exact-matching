"""Sections 104-105. Integer peeling, neutral subproblems, and block extraction.

Vertices can be any distinct integer IDs. All lengths and prices are doubled.
Costs, L, and K are plain integers. A forest is a tuple of Branch objects.
Rows are external and are not included in the input to the core decomposer.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import chain

if __package__:
    from .penalty_core import _optimum, _components
    from .general_cut import _components as children
else:
    from penalty_core import _optimum, _components
    from general_cut import _components as children


def _simple(V,E):
    best = {}
    for i,(x,y,c) in enumerate(E):
        if x==y or x not in V or y not in V:
            continue
        assert isinstance(c,int) and c>=0
        e = min(x,y),max(x,y)
        if e not in best or E[best[e]][2]<c:
            best[e] = i
    return best


def penalty(V,E,L):
    """Return (penalized value, optimum edge IDs) for ALL matchings."""
    assert isinstance(L,int) and L>=1
    ids = _simple(V,E)
    scores = {e:(2*L+E[i][2])*(len(V)+1)+1 for e,i in ids.items()}
    M = tuple(ids[e] for e in _optimum(V,scores))
    return sum(E[i][2] for i in M)-L*(len(V)-2*len(M)),M


def kernel(V,E,L):
    """Assumes the original graph has a PM. Return K, removed rows, tree."""
    V = frozenset(V)
    k,M = penalty(V,E,L)
    free = frozenset(v for i in M if not E[i][2] for v in E[i][:2])
    rows = V-free
    assert k>=0 and len(rows)<=(4*L+4)*k
    tree = peel(free,E,L)
    assert not tree.k and -2*L<=min(tree.r.values(),default=0)
    assert max(tree.r.values(),default=0)<=4*L
    return k,rows,tree


@dataclass(frozen=True)
class Branch:
    V: frozenset
    z: int
    h: int
    ports: frozenset
    kids: tuple


def _forest(V,r,Z):
    if not V:
        return ()
    kids = children(V,Z)
    nodes = {}
    for B in reversed(list(kids)):
        for C in kids[B]:
            if len(C)==1:
                v, = C
                nodes[C] = Branch(C,0,r[v],C,())
        if B==V:
            return tuple(nodes[C] for C in kids[B])
        sub = tuple(nodes[C] for C in kids[B])
        b = max(C.h for C in sub)
        ports = frozenset().union(*(C.ports for C in sub if C.h==b))
        nodes[B] = Branch(B,Z[B],b-Z[B],ports,sub)


@dataclass
class Tree:
    V: frozenset
    k: int
    W: tuple
    r: dict
    Z: dict
    roots: tuple

    def distance(self,u,v):
        return sum(z for B,z in self.Z.items() if (u in B)!=(v in B))


def peel(V,E,L,remove_complement=False,order=None):
    """Assumes an optimum at penalty L is perfect. No loop over large weights."""
    V = frozenset(V)
    ids = _simple(V,E)
    cost = {e:2*L+E[i][2] for e,i in ids.items()}
    W = tuple(ids[e] for e in _optimum(V,cost,cardinality=True))
    if 2*len(W)!=len(V):
        raise ValueError('No perfect matching')
    k = sum(E[i][2] for i in W)
    value = len(V)*L+k
    assert value==sum(cost[e] for e in _optimum(V,cost))
    y = dict.fromkeys(V,-L)
    if order is not None:
        assert sorted(order)==sorted(V)
    for v in sorted(V) if order is None else order:
        if not value:
            break
        drop = value-sum(cost[e] for e in _optimum(V-{v},cost))
        assert drop>=0
        if drop:
            y[v] += drop
            value -= drop
            for e in cost:
                if v in e:
                    cost[e] -= drop
    Z = Counter()
    last = 0
    for level in sorted({j for j in cost.values() if j>0}):
        for C in _components(V,cost,level):
            if len(C)>1:
                assert len(C)%2
                Z[C] += level-last
        last = level
    r = {v:2*y[v]+sum(z for F,z in Z.items() if v in F) for v in V}
    if remove_complement:
        for B in list(Z):
            if len(B)==len(V)-1:
                v, = V-B
                r[v] -= Z.pop(B)
    tree = Tree(V,k,W,r,dict(Z),_forest(V,r,Z))
    assert sum(r.values())-sum(Z.values())==2*k
    for (u,v),i in ids.items():
        cap = r[u]+r[v]-tree.distance(u,v)
        assert cap>=2*E[i][2] and (i not in W or cap==2*E[i][2])
    for B in Z:
        assert sum((E[i][0] in B)!=(E[i][1] in B) for i in W)==1
    return tree


@dataclass
class Block:
    O: frozenset
    T: tuple
    Z: tuple


def _expand(high,low,middle):
    ordinary = set()
    stack = list(high)
    while stack:
        D = stack.pop()
        if not D.kids:
            ordinary.update(D.V)
        else:
            b = D.h+D.z
            assert b>0
            assert sum((C.h==b)-(C.h==-b) for C in D.kids)==1
            for C in D.kids:
                if C.h==b:
                    stack.append(C)
                elif C.h==-b:
                    low.append(C)
                else:
                    assert -b<C.h<b
                    middle.append(C)
    return Block(frozenset(ordinary),tuple(low),tuple(middle))


def ordinary(forest):
    """Each odd branch is exposed at its own maximizers."""
    blocks = []
    for D in forest:
        if D.kids and D.h+D.z==0:
            assert all(C.h==0 for C in D.kids)
            blocks.extend(ordinary(D.kids))
        else:
            block = _expand((D,),[],[])
            assert len(block.O)==1+len(block.T) and block.O==D.ports
            blocks.append(block)
    return tuple(blocks)


def balanced(forest):
    """Return one simultaneous highest-positive round, or None at p=0."""
    if not forest:
        return None
    p = max(C.h for C in forest)
    assert p>=0 and Counter(C.h for C in forest)==Counter(-C.h for C in forest)
    if not p:
        return None
    block = _expand([C for C in forest if C.h==p],
                    [C for C in forest if C.h==-p],
                    [C for C in forest if abs(C.h)<p])
    assert len(block.O)==len(block.T)
    return block
