"""Conditional solver for minimum-weight perfect matchings of prescribed parity.

The second parity is only guaranteed optimal under the interval hypothesis
in parity_intervals.md (e.g. the condition of parity_shortcuts.md). Without it
an absent or suboptimal second label is inconclusive. Every witness is real.
"""
from itertools import combinations
import networkx as nx


def ids(P):
    while P:
        b=P&-P
        yield b.bit_length()-1
        P-=b


def card(P):return bin(P).count('1')


class Merge:
    def __init__(self,n,edges):
        self.E=tuple(edges)
        if type(n) is not int or n<0:raise ValueError("order")
        self.n=n
        self.V=(1<<n)-1
        self.inc=[0]*n
        self.ends=[]
        self.cost=[]
        self.sig=0
        for i,(a,b,w,p) in enumerate(self.E):
            if any(type(x) is not int for x in (a,b,w,p)) or not 0<=a<n or not 0<=b<n or a==b or p not in (0,1):
                raise ValueError("edge")
            self.ends.append((1<<a)|(1<<b))
            self.inc[a]|=1<<i
            self.inc[b]|=1<<i
            self.sig|=p<<i
            self.cost.append((w<<len(self.E))+(1<<i))

    def minimum(self,U):
        g=nx.Graph()
        g.add_nodes_from(ids(self.V^U))
        for j,(a,b,_,_) in enumerate(self.E):
            if self.ends[j]&U:continue
            if not g.has_edge(a,b) or g[a][b]['weight']<-self.cost[j]:
                g.add_edge(a,b,weight=-self.cost[j],index=j)
        pairs=nx.max_weight_matching(g,maxcardinality=True)
        if len(pairs)*2!=len(g):return None
        return sum(1<<g[a][b]['index'] for a,b in pairs)

    def value(self,P):return sum(self.cost[j] for j in ids(P))
    def label(self,P):return card(self.sig&P)%2

    def components(self,B):
        while B:
            z=B&-B
            C=0
            while z:
                bit=z&-z
                z-=bit
                if not B&bit:continue
                B-=bit
                C|=bit
                a,b,_,_=self.E[bit.bit_length()-1]
                z|=(self.inc[a]|self.inc[b])&B
            yield C

    def fill(self,U):
        if not U:return
        i=next(ids(U))
        for j in ids(self.inc[i]):
            if self.ends[j]&U==self.ends[j]:yield j

    def union_points(self,P):
        points=0
        for i in ids(P):points|=self.ends[i]
        return points

    def solve(self,minimum=None):
        if self.n%2:return {}
        if minimum is None:minimum=self.minimum
        X=minimum(0)
        if X is None:return {}
        D={}
        best={self.label(X):(self.value(X),X)}
        def insert(U,P):
            k=U,self.label(P)
            if k in D and D[k][1]==P:return
            w=self.value(P)
            if k not in D or w<D[k][0]:D[k]=w,P
        for a,b in combinations(range(self.n),2):
            U=(1<<a)|(1<<b)
            P=minimum(U)
            if P is not None:insert(U,P)
        old={}
        for t in range(self.n+1):
            begin=dict(D)
            by=[(k,b) for k,b in D.items() if old.get(k)!=b]
            if not by:break
            supports={p:self.union_points(X^p) for w,p in D.values()}
            for key,(w,P) in by:
                U=key[0]
                for e in self.fill(U):
                    R=P|(1<<e)
                    a=self.label(R)
                    if a not in best or w+self.cost[e]<best[a][0]:
                        best[a]=w+self.cost[e],R
                if t==self.n:continue
                for other,b in begin.items():
                    W=other[0]
                    if U&W:continue
                    Q=b[1]
                    if old.get(other)!=b and P>Q:continue
                    if not supports[P]&supports[Q]:
                        S=U|W
                        R=P^Q^X
                        # The base deviations are disjoint and leave exactly S exposed.
                        for i,j in combinations(ids(S),2):
                            T=(1<<i)|(1<<j)
                            for e in self.fill(T):insert(S^T,R|(1<<e))
                    else:
                        # For two overlapping intervals we can switch one of their
                        # two path components in either direction.
                        for C in self.components(P^Q):
                            B=self.union_points(C)&(U^W)
                            if card(U^B)==2:
                                insert(U^B,P^C)
                                insert(W^B,Q^C)
            old=begin
        out={}
        for p,(w,P) in best.items():
            assert self.union_points(P)==self.V and card(P)*2==self.n and self.label(P)==p
            assert self.value(P)==w
            out[p]=(w>>len(self.E),tuple(ids(P)))
        return out
