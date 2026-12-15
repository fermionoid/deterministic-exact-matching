"""A parsimonious reduction from Exact Matching to a cubic alternating ring.

Ring positions 2*i, 2*i+1 are L_i, R_i. Consecutive even/odd pairs are
blue, consecutive odd/even pairs (including wrap) are red. Every position
has one additional red chord. A nonempty subset of chords has a unique
completion if and only if its selected positions alternate in parity.

Run directly for structural, counting, and reconstruction tests.
"""
from dataclasses import dataclass
from itertools import chain
from random import Random


def pair(a,b):
    return (a,b) if a < b else (b,a)


def profile(m, chords):
    """Attainable red counts with exactly these red chords in the ring."""
    if not chords:
        return (0,m)
    pts = sorted(chain.from_iterable(chords))
    if any((a-b)%2 == 0 for a,b in zip(pts,pts[1:]+pts[:1])):
        return ()
    z = len(chords)
    for a,b in zip(pts,pts[1:]+pts[:1]):
        if a%2 == 0:
            z += ((b-a)%(2*m)-1)//2
    return (z,)


@dataclass
class Ring:
    n: int
    edges: tuple
    original_target: int
    target: int
    partner: tuple
    shadows: tuple
    links: tuple
    guards: tuple
    core: tuple

    @property
    def m(self):
        return len(self.partner)//2

    def blue_form(self):
        """Exchange colours and relabel old position 1 as position 0."""
        m = self.m
        return (m, [pair((a-1)%(2*m),(b-1)%(2*m))
                    for a,b in enumerate(self.partner) if a < b], m-self.target)

    def _validate(self, selected):
        selected = tuple(selected)
        if any(type(i) is not int or not 0 <= i < len(self.edges) for i in selected):
            raise ValueError("invalid original edge index")
        pts = sorted(chain.from_iterable(self.edges[i][:2] for i in selected))
        if pts != list(range(self.n)) or sum(self.edges[i][2] for i in selected) != self.original_target:
            raise ValueError("not an original solution")
        return selected

    def lift(self, original):
        """Return a ring perfect matching as pairs of positions."""
        ids = self._validate(original)
        chosen = list(self.shadows)+[self.links[i] for i in ids]
        assert profile(self.m, chosen) == (self.target,)
        points = sorted(chain.from_iterable(chosen))
        for a,b in zip(points,points[1:]+[points[0]+2*self.m]):
            chosen.extend(pair(j%(2*self.m),(j+1)%(2*self.m)) for j in range(a+1,b,2))
        return chosen

    def project(self, matching):
        """Validate a target ring matching and return original edge indices."""
        used = set()
        chords = set()
        red = 0
        for a,b in matching:
            a,b = pair(a,b)
            if not 0 <= a < b < 2*self.m or a in used or b in used:
                raise ValueError("invalid endpoints")
            used.update((a,b))
            if self.partner[a] == b:
                chords.add((a,b))
                red += 1
            elif b == a+1:
                red += a%2
            elif a == 0 and b == 2*self.m-1:
                red += 1
            else:
                raise ValueError("not a ring edge")
        if len(used) != 2*self.m or red != self.target:
            raise ValueError("wrong size or colour count")
        return self._validate(i for i, e in enumerate(self.links) if e in chords)


def build_ring(n, edges, r, sides=None):
    """Build a ring after trivial rejections. Parallel input edges are allowed.

    The input has even n>0, no isolated vertices, distinct endpoints per edge,
    and 0<=r<=n//2. If a proper binary bipartition is supplied, the output
    is also bipartite. No assumption of existence of a matching is needed.
    """
    edges = tuple(edges)
    if not (n > 0 and n%2 == 0 and 0 <= r <= n//2):
        raise ValueError("handle trivial inputs first")
    d = [0]*n
    for u,v,c in edges:
        if not (0 <= u < n and 0 <= v < n and u != v and c in (0,1)):
            raise ValueError("invalid edge")
        d[u] += 1
        d[v] += 1
    if min(d) == 0:
        raise ValueError("isolated vertex")
    if sides is not None:
        if (len(sides) != n or not set(sides) <= {0,1}
                or sum(sides) != n//2 or any(sides[u] == sides[v] for u,v,_ in edges)):
            raise ValueError("not a balanced bipartition")
        order = [v for bit in (0,1) for v in range(n) if sides[v] == bit]
        flip = list(sides)
    else:
        order = list(range(n))
        flip = [0]*n
    N = n//2
    q = max(N+1,2*max(d)+2)
    T = (q+2)*N+r
    # The same graph encodes every original red layer in a single interval.
    max_target = (q+3)*N
    ports = []
    seen = [set() for _ in range(n)]
    for u,v,c in edges:
        # A port with label a leaves a red ring edges inside its vertex block.
        a = next(j for j in range(1,q+1)
                 if j not in seen[u] and q+c-j not in seen[v])
        b = q+c-a
        seen[u].add(a)
        seen[v].add(b)
        ports.append((q-a,q-b))
    sizes = [q+1]*n
    s = sum(sizes)-len(edges)-N
    widths = [s//n+int(i<s%n) for i in range(n)]
    assert min(widths) >= 2
    start = []
    guards = []
    m = 0
    for i,w in enumerate(widths):
        start.append(m)
        m += sizes[i]
        length = w*(max_target+2)
        guards.append((m,length,w))
        m += length
    def pos(b,x):
        return 2*start[b]+(2*sizes[b]-1-x if flip[b] else x)
    partner = [-1]*(2*m)
    def put(u,v):
        assert u != v and (u-v)%(2*m) not in (1,2*m-1)
        assert partner[u] == partner[v] == -1
        if sides is not None:
            assert (u-v)%2 == 1
        partner[u],partner[v] = v,u
        return pair(u,v)
    shadows = tuple(put(pos(u,2*q+1),pos(v,2*q+1))
                    for u,v in zip(order[:N],order[N:]))
    links = [put(pos(u,2*i),pos(v,2*j))
             for (u,v,_),(i,j) in zip(edges,ports)]
    core = [pos(b,i) for b,size in enumerate(sizes) for i in range(2*size)]
    free = [v for v in core if partner[v] < 0]
    protected = []
    for p,length,w in guards:
        for i in range(length-w):
            put(2*(p+i)+1,2*(p+i+w))
        protected.extend(2*(p+i) for i in range(w))
        protected.extend(2*(p+length-w+i)+1 for i in range(w))
    assert len(protected) == len(free) == 2*s
    if sides is not None:
        free.sort(key=lambda x: x%2)
        protected.sort(key=lambda x: 1-x%2)
    # Avoid the single forbidden partner of any boundary vertex.
    # Those forbidden pairs are disjoint, so swapping repairs a conflict
    # and introduces none. Each group has size at least two.
    for i,a in enumerate(free):
        if (a-protected[i])%(2*m) in (1,2*m-1):
            j = i+1 if i%s == 0 else i-1
            protected[i],protected[j] = protected[j],protected[i]
    for a,b in zip(free,protected):
        put(a,b)
    assert min(partner) >= 0
    return Ring(n,edges,r,T,tuple(partner),shadows,tuple(links),tuple(guards),tuple(core))


def _matchings(adj, remaining):
    """Independent enumeration, keeping parallel edge IDs."""
    if not remaining:
        yield ()
        return
    u = min(remaining)
    for v,c,e in adj[u]:
        if v in remaining:
            for rest in _matchings(adj, remaining-{u,v}):
                yield ((u,v,c,e),)+rest


def _original(n, edges):
    adj = [[] for _ in range(n)]
    for i,(u,v,c) in enumerate(edges):
        adj[u].append((v,c,i))
        adj[v].append((u,c,i))
    return [(sum(x[2] for x in M), tuple(sorted(x[3] for x in M)))
            for M in _matchings(adj,set(range(n)))]


def _check(G):
    m = G.m
    core = set(G.core)
    adj = {u:[] for u in core}
    for u,v in enumerate(G.partner):
        assert G.partner[v] == u and (v-u)%(2*m) not in (0,1,2*m-1)
    for u in core:
        for v,c in ((u^1,0),((u+(1 if u%2 else -1))%(2*m),1),(G.partner[u],1)):
            if v in core:
                adj[u].append((v,c,None))
    # Check every guard with an explicit shortest path on its red arcs.
    for p,length,w in G.guards:
        dist = [0]*w+[length]* (length-w)
        for i in range(length):
            u = 2*(p+i)+1
            for v in ((u+1)%(2*m), G.partner[u]):
                if 2*p <= v < 2*(p+length):
                    j = v//2-p
                    assert v%2 == 0 and i < j
                    dist[j] = min(dist[j],dist[i]+1)
                else:
                    assert i >= length-w
            for v in ((u-2)%(2*m),G.partner[u-1]):
                if not 2*p <= v < 2*(p+length):
                    assert i < w
        assert min(dist[-w:]) > G.target
    # Every target solution is now confined to the core. Re-enumerate it
    # from the induced, uncontracted core graph, including all blue edges.
    sols = []
    for M in _matchings(adj,core):
        if sum(e[2] for e in M) != G.target:
            continue
        active = {pair(a,b) for a,b,_,_ in M if G.partner[a] == b}
        assert profile(m,active) == (G.target,)
        sols.append(tuple(i for i,chord in enumerate(G.links) if chord in active))
    original = sorted(x for r,x in _original(G.n,G.edges) if r == G.original_target)
    assert sorted(sols) == original
    for ids in original:
        match = G.lift(ids)
        assert G.project(match) == ids
        m,blue,target = G.blue_form()
        blue = set(blue)
        converted = [pair((x-1)%(2*m),(y-1)%(2*m)) for x,y in match]
        assert all((b-a in (1,2*m-1)) or (a,b) in blue for a,b in converted)
        assert sum((a%2 if b == a+1 else 1) for a,b in converted
                   if (a,b) not in blue) == target


def _test():
    from itertools import combinations, product
    ring = build_ring(2,[(0,1,0)],0)
    for i in (-1,1,False):
        try:
            ring.lift([i])
        except ValueError:
            continue
        raise AssertionError("invalid original edge accepted")
    count = 0
    for colours in product((None,0,1), repeat=6):
        edges = [(u,v,c) for (u,v),c in zip(combinations(range(4),2),colours) if c is not None]
        if len({x for e in edges for x in e[:2]}) < 4:
            continue
        for r in range(3):
            _check(build_ring(4,edges,r))
            count += 1
    rng = Random(641)
    for n in (2,4,6,8):
        for _ in range(6):
            sides = [0]*(n//2)+[1]*(n//2)
            edges = [(i,i+n//2,rng.randrange(2)) for i in range(n//2)]
            edges.extend((rng.randrange(n//2),rng.randrange(n//2,n),rng.randrange(2)) for _ in range(4))
            for r in range(n//2+1):
                _check(build_ring(n,edges,r,sides))
                count += 1
    print(count, "graph-target pairs checked, including projection and guard bounds")


if __name__ == "__main__":
    _test()
