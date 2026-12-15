"""Red-count spectra for near matchings avoiding one hole and for a hub.

Input rows (u,v,w) have a binary cost w. Vertex numbers are 0..n-1 and
parallel edges are distinguished by input indices. Requires networkx.
Outputs are dictionaries cost -> sorted edge IDs. The covered hypothesis
is checked; it is not necessary for the caller to supply any witnesses.
"""
from itertools import chain, combinations
import networkx as nx


class Solver:
    def __init__(self,n,edges):
        if type(n) is not int or n<0:raise ValueError("invalid order")
        self.V=frozenset(range(n))
        self.E=tuple(edges)
        self.cache={}
        for u,v,c in self.E:
            if any(type(x) is not int for x in (u,v,c)) or u not in self.V or v not in self.V or u==v or c not in (0,1):
                raise ValueError("expected a loopless edge with binary cost")

    def value(self,M):
        return sum(self.E[e][2] for e in M)

    def mate(self,M):
        pair={}
        for e in M:
            u,v,_=self.E[e]
            assert u not in pair and v not in pair
            pair[u]=pair[v]=e
        return pair

    def other(self,e,u):
        a,b,_=self.E[e]
        assert u==a or u==b
        return u^a^b

    def hole(self,V,M):
        pair=self.mate(M)
        assert len(pair)==len(V)-1 and set(pair)<=V
        return next(iter(V-pair.keys()))

    def pm(self,V,high=False):
        V=frozenset(V)
        key=(V,high)
        if key in self.cache:return self.cache[key]
        g=nx.Graph()
        g.add_nodes_from(sorted(V))
        for e,(u,v,c) in enumerate(self.E):
            if u in V and v in V:
                w=c if high else -c
                if not g.has_edge(u,v) or g[u][v]['weight']<w:
                    g.add_edge(u,v,weight=w,id=e)
        pairs=nx.max_weight_matching(g,maxcardinality=True)
        M=None if 2*len(pairs)!=len(V) else frozenset(g[u][v]['id'] for u,v in pairs)
        self.cache[key]=M
        return M

    def ends(self,V):
        """Min, max and adjacent distinct costs of perfect matchings."""
        raw=self.pm(V)
        if raw is None:return {}
        lo=self.value(raw)
        high=self.pm(V,True)
        hi=self.value(high)
        rows={lo:raw,hi:high}
        if hi<=lo+1:return rows
        E=[i for i,(u,v,_) in enumerate(self.E) if u in V and v in V]
        for pins in chain(combinations(E,1),combinations(E,2)):
            removed={x for e in pins for x in self.E[e][:2]}
            if len(removed)!=2*len(pins):continue
            for maximize in (False,True):
                M=self.pm(V-removed,maximize)
                if M is not None:
                    N=M|frozenset(pins)
                    rows.setdefault(self.value(N),N)
            if lo+1 in rows and hi-1 in rows:break
        costs=sorted(rows)
        return {t:rows[t] for t in costs[:2]+costs[-2:]}

    def split(self,V):
        D={v for v in V if self.pm(V-{v}) is not None}
        if not D:raise ValueError("no near matching")
        U=set(D)
        for a,b,_ in self.E:
            if a in V and b in V and (a in D or b in D):U.update((a,b))
        return frozenset(U),V-U

    def move(self,V,M,e):
        """Enter edge e from the current hole. Return new matching and exit edge."""
        h=self.hole(V,M)
        j=self.other(e,h)
        f=self.mate(M)[j]
        return (M-{f})|{e},f

    def route(self,V,M,N):
        """Entering edges on the simple alternating path from hole(M) to hole(N)."""
        v=self.hole(V,M)
        z=self.hole(V,N)
        left,right=self.mate(M),self.mate(N)
        result=[]
        while v!=z:
            e=right[v]
            result.append(e)
            w=self.other(e,v)
            v=self.other(left[w],w)
            assert 2*len(result)<len(V)
        return result

    def cycles(self,M,N):
        """Edge IDs of symmetric difference cycles. The holes agree."""
        unseen=set(M^N)
        a,b=self.mate(M),self.mate(N)
        assert a.keys()==b.keys()
        result=[]
        while unseen:
            start=self.E[min(unseen)][0]
            v=start
            C=set()
            while True:
                for T in (a,b):
                    e=T[v];unseen.remove(e);C.add(e)
                    v=self.other(e,v)
                if v==start:break
            result.append(frozenset(C))
        return result

    def entrance(self,V,M,group):
        """Stop at the first encounter with one of the specified cycles."""
        ids={v:i for i,C in enumerate(group) for e in C for v in self.E[e][:2]}
        for v in sorted(ids):
            N=self.pm(V-{v})
            if N is None:continue
            path=self.route(V,M,N)
            for j,e in enumerate(path):
                hits=[u for u in self.E[e][:2] if u in ids]
                if hits:return ids[hits[0]],path[:j+1]
        raise AssertionError("cycle inaccessible under coverage hypothesis")

    def flip(self,V,M,C,entrance=None):
        """Use a detour avoiding the starting hole until the final step."""
        path=self.entrance(V,M,[C])[1] if entrance is None else entrance
        target=M^C
        z=self.hole(V,M)
        undo=[]
        for e in path:
            M,f=self.move(V,M,e)
            assert self.hole(V,M)!=z
            undo.append(f)
            yield M
        add=self.mate(target&C)
        for _ in range(len(C)//2):
            h=self.hole(V,M)
            M,_=self.move(V,M,add[h])
            yield M
        for e in reversed(undo[:-1]):
            M,_=self.move(V,M,e)
            yield M
        assert M==target and self.hole(V,M)==z

    def active(self,U):
        """All costs on the part covered by exposable vertices and their neighbors."""
        D=sorted(v for v in U if self.pm(U-{v}) is not None)
        M=min((self.pm(U-{v}) for v in D),key=self.value)
        N=max((self.pm(U-{v},True) for v in D),key=self.value)
        lo,hi=self.value(M),self.value(N)
        rows={lo:M}
        for e in self.route(U,M,N):
            M,_=self.move(U,M,e)
            rows.setdefault(self.value(M),M)
        for C in self.cycles(M,N):
            for M in self.flip(U,M,C):rows.setdefault(self.value(M),M)
        assert M==N and set(rows)==set(range(lo,hi+1))
        return rows

    def interior(self,V,b,M,N):
        """Produce all open-interval witnesses by at most two orderings per value."""
        rows={}
        steps=[]
        for C in self.cycles(M,N):
            if self.value(C&N)>self.value(C&M):steps.append(C)
        def visit(Z,C,path=None):
            for Q in self.flip(V,Z,C,path):
                if self.hole(V,Q)!=b:rows.setdefault(self.value(Q),Q)
        A,B=self.value(M),self.value(N)
        for i,C in enumerate(steps):
            visit(M,C)
            X=M^C
            t=self.value(X)
            if i+1<len(steps) and t not in rows:
                F=steps[i+1]
                Y=M^F
                if self.value(Y)!=t:
                    visit(M,F)
                    visit(Y,C)
                else:
                    idx,path=self.entrance(V,X,[C,F])
                    flip=(C,F)[idx]
                    visit(X,flip,path)
                    visit(Y,flip,path)
                assert t in rows
            M=X
        assert all(t in rows for t in range(A+1,B))
        return rows

    def avoid(self,V,b):
        if type(b) is not int or b not in V or len(V)%2!=1:raise ValueError("invalid forbidden hole")
        U,C=self.split(V)
        if C:raise ValueError("exposable vertices do not dominate")
        J=V-{b}
        low=self.pm(J)
        if low is None:return self.active(V)
        high=self.pm(J,True)
        rows=self.interior(V,b,low,high)
        for f,(x,y,_) in enumerate(self.E):
            if b not in (x,y) or x not in V or y not in V:continue
            j=self.other(f,b)
            active,fixed=self.split(J-{j})
            left=self.active(active)
            right=self.ends(fixed)
            for m in left.values():
                for p in right.values():
                    W=m|p|{f}
                    assert self.hole(V,W)!=b
                    rows.setdefault(self.value(W),W)
        return rows


def avoid(n,edges,b):
    s=Solver(n,edges)
    return {w:sorted(M) for w,M in s.avoid(s.V,b).items()}


def hub(n,edges,o,b,d):
    """All perfect matching costs. Every nonexceptional spoke has color d."""
    s=Solver(n,edges)
    if n%2 or any(type(x) is not int for x in (o,b,d)) or o not in s.V or b not in s.V-{o} or d not in (0,1):
        raise ValueError("invalid hub, exception or color")
    V=s.V-{o}
    spokes={h:[] for h in V}
    for i,(u,v,c) in enumerate(s.E):
        if o not in (u,v):continue
        h=s.other(i,o)
        if h!=b and c!=d:raise ValueError("exception outside b")
        spokes[h].append(i)
    if any(not spokes[h] for h in V-{b}):raise ValueError("missing required spoke")
    rows={}
    for M in s.avoid(V,b).values():
        h=s.hole(V,M)
        F=M|{spokes[h][0]}
        rows.setdefault(s.value(F),sorted(F))
    if spokes[b]:
        for m in s.ends(V-{b}).values():
            for f in spokes[b]:
                F=m|{f}
                rows.setdefault(s.value(F),sorted(F))
    return rows
