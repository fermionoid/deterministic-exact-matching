"""Parsimonious Exact Matching reduction to a red tree of radius three.

The blue edges form a perfect matching. Every edge of the output belongs
to some perfect matching. Both lift() and project() preserve the original
edge indices, including for parallel edges. No third-party dependencies.
"""
from dataclasses import dataclass


def _check(n, edges, ids):
    ids = tuple(sorted(ids))
    if (len(ids)!= n//2 or any(not isinstance(i,int) or not 0<=i<len(edges) for i in ids)
            or sorted(v for i in ids for v in edges[i][:2])!=list(range(n))):
        raise ValueError("not a perfect matching")
    return ids, sum(edges[i][2] for i in ids)


@dataclass(frozen=True)
class Tree:
    original_n: int
    original: tuple
    n: int
    edges: tuple
    first: tuple
    second: tuple
    hub_edges: tuple

    def target(self,r):
        N = self.original_n//2
        return (4*N+8)*N+4*r

    def lift(self, matching):
        ids,r = _check(self.original_n,self.original,matching)
        selected = set(ids)
        out = list(self.hub_edges)
        for i,path in enumerate(self.first):
            if path:
                out.extend(path[(0 if i in selected else 1)::2])
        for path in self.second:
            out.extend(path[1::2])
        out,w = _check(self.n,self.edges,out)
        assert w==self.target(r)
        return out

    def project(self, matching, r):
        ids,w = _check(self.n,self.edges,matching)
        if not 0<=r<=self.original_n//2 or w!=self.target(r):
            raise ValueError("wrong target")
        used = set(ids)
        original = tuple(i for i,path in enumerate(self.first) if path and path[0] in used)
        assert set(self.hub_edges)<=used and self.lift(original)==ids
        return original


def reduce_to_tree(n, edges):
    """Use after trivial checks for empty, odd order, or isolated vertices."""
    edges = tuple(edges)
    if not isinstance(n,int) or n<=0 or n%2:
        raise ValueError("need a positive even order")
    incident = set()
    for u,v,c in edges:
        if not (isinstance(u,int) and isinstance(v,int) and 0<=u<n and 0<=v<n
                and isinstance(c,int) and c in (0,1)):
            raise ValueError("invalid input")
        if u!=v:
            incident.update((u,v))
    if len(incident)!=n:
        raise ValueError("isolated vertex")
    p,q,X,Y,A,B = range(n,n+6)
    pot = [0]*(n+6)
    out = [(p,X,0),(q,Y,0),(A,B,0),(p,q,1),(p,Y,1),(q,X,1),(X,A,1),(Y,B,1)]
    out.extend((q,i,1) for i in range(n))

    def path(u,v,length,start):
        ids = []
        a = u
        for j in range(length):
            red = start ^ (j&1)
            s = (red-pot[a])%4
            if j+1<length:
                b = len(pot)
                pot.append(s)
            else:
                b = v
                assert pot[b]==s
            ids.append(len(out))
            out.append((a,b,red))
            if red and 0<j<length-1:
                port = max((a,b),key=lambda z:pot[z])
                assert pot[port]!=0
                out.append((p,port,1))
            a = b
        return tuple(ids)

    first = tuple(path(u,v,2*(8+4*c)-1,1) if u!=v else () for u,v,c in edges)
    second = tuple(path(u,u+1,4*n+1,0) for u in range(0,n,2))
    return Tree(n,edges,len(pot),tuple(out),first,second,(0,1,2))


def _structure(t):
    assert len(set((min(u,v),max(u,v)) for u,v,c in t.edges))==len(t.edges)
    _check(t.n,t.edges,[i for i,(_,_,c) in enumerate(t.edges) if not c])
    red = [[] for _ in range(t.n)]
    for u,v,c in t.edges:
        if c:
            red[u].append(v)
            red[v].append(u)
    assert sum(map(len,red))==2*(t.n-1)
    def farthest(a):
        dist,queue = {a:0},[a]
        for u in queue:
            for v in red[u]:
                if v not in dist:
                    queue.append(v)
                    dist[v] = dist[u]+1
        assert len(dist)==t.n
        return queue[-1],dist[queue[-1]]
    leaf,d = farthest(t.original_n)
    assert d==3 and farthest(leaf)[1]==5


def _list(n, edges):
    """Enumerate using vertex degrees only, without gadget information."""
    adj = [[] for _ in range(n)]
    for i,(u,v,_) in enumerate(edges):
        if u!=v:
            adj[u].append((v,i))
            adj[v].append((u,i))
    order = sorted(range(n),key=lambda v:len(adj[v]))
    stack = [(set(range(n)),())]
    while stack:
        free,ids = stack.pop()
        while free:
            choices = None
            for u in order:
                if u not in free:
                    continue
                available = [(u,v,i) for v,i in adj[u] if v in free]
                if choices is None or len(available)<len(choices):
                    choices = available
                if len(choices)<=1:
                    break
            if not choices:
                break
            if len(choices)>1:
                for u,v,i in choices[1:]:
                    stack.append((free-{u,v},ids+(i,)))
            u,v,i = choices[0]
            free.remove(u)
            free.remove(v)
            ids += (i,)
        if not free:
            yield tuple(sorted(ids))


def _test():
    from itertools import combinations,product
    from random import Random
    total = count = pairs = found = 0

    def check(n,edges):
        nonlocal total,count,pairs,found
        t = reduce_to_tree(n,edges)
        _structure(t)
        ori = set(_list(n,edges))
        lift = {t.lift(ids):ids for ids in ori}
        targets = {t.target(r):r for r in range(n//2+1)}
        support = set()
        for matching in _list(t.n,t.edges):
            support.update(matching)
            w = sum(t.edges[i][2] for i in matching)
            if w in targets:
                assert lift.pop(matching)==t.project(matching,targets[w])
                found += 1
            count += 1
        assert not lift and len(support)==len(t.edges), (n,edges,lift,set(range(len(t.edges)))-support)
        total += 1
        pairs += len(targets)

    for colours in product((None,0,1),repeat=6):
        edges = [(a,b,c) for (a,b),c in zip(combinations(range(4),2),colours)
                 if c is not None]
        if len({u for a,b,_ in edges for u in (a,b)})==4:
            check(4,edges)
    rng = Random(35)
    for n in (2,4,6):
        for _ in range(10):
            e = [(i,i+1,rng.randrange(2)) for i in range(0,n,2)]
            e.extend((rng.randrange(n),rng.randrange(n),rng.randrange(2))
                     for _ in range(3))
            check(n,e)
    print(total,"graphs",pairs,"targets",count,"output matchings",found,"lifts")


if __name__=="__main__":
    _test()
