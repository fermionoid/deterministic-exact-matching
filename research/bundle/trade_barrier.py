"""A cubic, bipartite obstruction to bounded local improvements.

See trade-barrier.md. Vertices and edge indices start at zero. The checks
construct a target cover of *all* physical edges, without searching over
the product family. No graph package is needed.
"""
from collections import Counter
from itertools import combinations, permutations
from math import isqrt

PERMS = tuple(permutations(range(3)))


class Family:
    def __init__(self, d):
        if not isinstance(d, int) or d < 1:
            raise ValueError("d must be a positive integer")
        k, length = 18*d, 2*d+1
        self.k, self.d, self.length = k, d, length
        self.n = 2*k*(k+6)
        self.r = (k//2)*((k+6)//2 + 1)
        self.edges, self.side = [], {}
        self.paths, self.links = {}, {}

        def add(u, v, red):
            self.edges.append((min(u,v), max(u,v), int(red)))
            return len(self.edges)-1

        for a in range(2*k):
            base = a*(k+6)
            for x in range(6):
                self.side[base+x] = int(x>=3)
            for x in range(3):
                for y in range(3):
                    start = base+6+2*d*(3*x+y)
                    chain = [base+x] + list(range(start,start+2*d)) + [base+3+y]
                    for s, u in enumerate(chain):
                        self.side[u] = s%2
                    ids = []
                    for s, (u,v) in enumerate(zip(chain,chain[1:])):
                        red = k <= a < k+k//2 or (a>=k+k//2 and x==0 and y<2 and s==0)
                        ids.append(add(u,v,red))
                    self.paths[a,x,y] = ids
        for i in range(k):
            for j in range(k):
                parity = (i+j)%2
                u = i*(k+6)+6+2*(j//2)+parity
                v = (k+j)*(k+6)+6+2*(i//2)+1-parity
                self.links[i,j] = add(u,v,True)

    def fill(self, a, perm, gap=None):
        """Delete a socket pair on an unused path when gap is supplied."""
        for x in range(3):
            for y in range(3):
                used = perm[x] == y
                removed = None
                if gap is not None and gap//self.d == 3*x+y:
                    assert not used
                    removed = 2*(gap%self.d)+1
                for s, e in enumerate(self.paths[a,x,y]):
                    if used == (s%2 == 0) and s != removed:
                        yield e

    def witness(self, square=None, drops=(), fixed=None, rotate=0):
        """Use the four links of one square, or no links. Indices of
        dropped flexible cells are relative to the B side."""
        k, gaps = self.k, {}
        selected = []
        if square is not None:
            a,b = square
            for i in [2*a,2*a+1]:
                gaps[i] = b
                for j in [2*b,2*b+1]:
                    gaps[k+j] = a
                    selected.append(self.links[i,j])
        for cell in range(2*k):
            gap = gaps.get(cell)
            candidates = []
            for p in PERMS:
                if cell >= k+k//2 and (p[0]==2) != (cell-k in drops):
                    continue
                if gap is not None:
                    x,y = divmod(gap//self.d,3)
                    if p[x] == y:
                        continue
                if fixed is not None and cell==fixed[0] and p!=fixed[1]:
                    continue
                candidates.append(p)
            assert candidates
            selected.extend(self.fill(cell,candidates[rotate%len(candidates)],gap))
        return selected

    def cover(self):
        k = self.k
        for r in range(6):
            yield self.witness(rotate=r)
        for a in range(k//2):
            for b in range(k//2):
                uniform = sum(j<k//2 for j in (2*b,2*b+1))
                inactive = [j for j in range(k//2,k) if j//2 != b]
                yield self.witness((a,b),inactive[:4-uniform])
        for j in range(k//2,k):
            other = k//2 if j+1==k else j+1
            for p in PERMS:
                if p[0]==2:
                    yield self.witness((0,0),[j,other],(k+j,p))

    def check(self, ids):
        assert len(ids) == self.n//2
        vertices = {v for e in ids for v in self.edges[e][:2]}
        assert len(vertices) == self.n
        return sum(self.edges[e][2] for e in ids)


def run(d):
    g = Family(d)
    assert len(g.edges)==3*g.n//2 and len(g.side)==g.n
    assert all(0<=u<v<g.n and g.side[u]!=g.side[v] for u,v,_ in g.edges)
    assert len({(u,v) for u,v,_ in g.edges}) == len(g.edges)
    adj = [[] for _ in range(g.n)]
    for a,b,_ in g.edges:
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(ns)==3 for ns in adj)
    assert len({tuple(sorted(pair)) for ns in adj for pair in combinations(ns,2)})==3*g.n
    seen = set()
    count = 0
    for m in g.cover():
        assert g.check(m)==g.r
        count += 1
        seen.update(m)
    assert len(seen)==len(g.edges)
    below = g.check(g.witness(drops=range(g.k//2,g.k)))
    above = g.check(g.witness((0,0)))
    assert below==g.r-g.k//2 and above==g.r+2
    states = [set(g.fill(0,p)) for p in PERMS]
    sizes = [len(a^b) for a,b in combinations(states,2)]
    assert min(sizes)==4*g.length
    assert all(num%2==0 for num in Counter(e for s in states for e in s).values())
    assert g.k == (isqrt(9+g.n//2)-3)
    return dict(d=d,n=g.n,m=len(seen),target=g.r,below=below,above=above,
                cover=count,distance=min(sizes),rank_bound=2*g.k)


if __name__ == '__main__':
    import sys, json
    print(json.dumps(run(int(sys.argv[1]))))
