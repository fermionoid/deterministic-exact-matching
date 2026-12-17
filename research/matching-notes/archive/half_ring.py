"""Section 66. Parsimonious reduction to the central weight on one cycle.

Vertices are consecutive clockwise positions. Edge IDs below 2*k are the
Hamilton cycle edges i--(i+1) mod 2*k, with colour i mod 2. The remaining
edge IDs are red chords. The blue graph is a perfect matching, and every
red component is a path on 2 or 4 vertices. Every edge is allowed.
"""
from dataclasses import dataclass
from itertools import chain


def _check(n,E,r,M):
    M = tuple(sorted(M))
    if any(not isinstance(e,int) or not 0<=e<len(E) for e in M):
        raise ValueError("invalid edge ID")
    if sorted(x for e in M for x in E[e][:2])!=list(range(n)):
        raise ValueError("not a perfect matching")
    if sum(E[e][2] for e in M)!=r:
        raise ValueError("wrong weight")
    return M


@dataclass
class HalfRing:
    n:int
    original:tuple
    r:int
    k:int
    chords:tuple
    anchor:int
    steps:tuple
    starts:tuple
    pairs:tuple

    @property
    def target(self):
        return self.k//2

    def edges(self):
        """Iterate over the expanded graph, keeping the original edge IDs."""
        for i in range(2*self.k):
            yield i,(i+1)%(2*self.k),i%2
        for u,v in self.chords:
            yield u,v,1

    def complete(self,idx):
        """Expand a nonempty set of chord indices, if its endpoints alternate."""
        idx = tuple(idx)
        if not idx or len(set(idx))!=len(idx) or any(
                not 0<=i<len(self.chords) for i in idx):
            raise ValueError("expected distinct nonempty chord indices")
        pts = sorted(chain.from_iterable(self.chords[i] for i in idx))
        out = [2*self.k+i for i in idx]
        for a,b in zip(pts,pts[1:]+[pts[0]+2*self.k]):
            if (a-b)%2==0:
                raise ValueError("chord endpoints cannot be completed")
            out.extend(i%(2*self.k) for i in range(a+1,b,2))
        return tuple(sorted(out))

    def lift(self,matching):
        M = _check(self.n,self.original,self.r,matching)
        selected = M+tuple(range(len(self.original),self.anchor))+(2*self.anchor,)
        return _check(2*self.k,tuple(self.edges()),self.target,self.complete(selected))

    def project(self,matching):
        M = _check(2*self.k,tuple(self.edges()),self.target,matching)
        idx = (i-2*self.k for i in M if 2*self.k<=i<2*self.k+len(self.original))
        return _check(self.n,self.original,self.r,idx)


def build(n,edges,r,sides=None):
    """Build after checking odd order, isolated vertices, target and loops.

    Parallel input edges are allowed. Optional sides gives a balanced bipartition.
    For large instances, inspect k and chords before materializing edges().
    """
    E = tuple(edges)
    if (not isinstance(n,int) or n<=0 or n%2 or not isinstance(r,int)
            or not 0<=r<=n//2):
        raise ValueError("handle trivial instances first")
    deg = [0]*n
    for u,v,w in E:
        if (not isinstance(u,int) or not isinstance(v,int) or not isinstance(w,int) or
                not (0<=u<n and 0<=v<n and u!=v and w in (0,1))):
            raise ValueError("invalid loopless graph")
        deg[u] += 1
        deg[v] += 1
    if not min(deg):
        raise ValueError("handle isolated vertices first")
    N = n//2
    order = list(range(n))
    flip = [0]*n
    if sides is not None:
        if (len(sides)!=n or not all(isinstance(v,int) for v in sides)
                or set(sides)!={0,1} or sum(sides)!=N or
                any(sides[u]==sides[v] for u,v,w in E)):
            raise ValueError("expected a balanced bipartition")
        order = sorted(order,key=lambda i:sides[i])
        flip = list(sides)
    q = max(N+1,2*max(deg)+2)
    t = (2*q+2)*N+2*r
    # Even boundary prices give a parity potential on the unflipped ring.
    L = t+2
    ports = [set() for _ in range(n)]
    links = []
    for u,v,w in E:
        a = next(a for a in range(1,q+1) if
                 a not in ports[u] and q+w-a not in ports[v])
        b = q+w-a
        ports[u].add(a)
        ports[v].add(b)
        links.append(((u,q-a,0),(v,q-b,0)))
    for i in range(N):
        links.append(((order[i],q,1),(order[i+N],q,1)))
    # Each original incidence has its own guard pair in the following gap.
    gaps = [[] for _ in range(n)]
    for e,link in enumerate(links):
        for u,j,side in link:
            gaps[u].append(e)
    steps,core,guard = [],{},{}
    for u in order:
        core[u] = len(steps)
        steps.extend([2]*q+[L])
        for e in gaps[u]:
            guard[u,e] = len(steps)
            steps.append(L)
    # Replace the last expensive boundary by a path through two selector pairs.
    m = sum(steps[:-1])
    l0,l1,l2 = 2*m+3,m+2,2*t+3
    steps[-1:] = [l1,l0,l2]
    starts = [0]
    for w in steps:
        starts.append(starts[-1]+2*w)
    k = starts.pop()//2
    assert k==2*(t+l0+1) and k%4==0
    chords,mirrors = [],[]
    for e,link in enumerate(links):
        ends,other = [],[]
        for u,j,side in link:
            offset = q-j if flip[u] else j
            s = side^flip[u]
            ends.append(starts[core[u]+offset]+s)
            other.append(starts[guard[u,e]]+1-s)
        chords.append(tuple(sorted(ends)))
        mirrors.append(tuple(sorted(other)))
    c = len(chords)
    chords.extend(mirrors)
    chords.append((starts[-2],starts[-1]+1))
    return HalfRing(n,E,r,k,tuple(chords),c,tuple(steps),tuple(starts),
                    tuple((i,i+c) for i in range(c)))
