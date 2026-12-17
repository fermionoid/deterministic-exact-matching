"""Section 88. Exact representative crossing edges by independent-set tests.

Vertices of each shore have their own local indices starting at zero.
Input internal edges have no cost, crossing edges are (left, right, cost).
No random or symbolic tests are used.
"""
from itertools import combinations

if __package__:
    from .unweighted import maximum
else:
    from unweighted import maximum


class Shore:
    def __init__(self, n, edges, ports):
        self.n, self.edges, self.ports = n, tuple(edges), frozenset(ports)
        if n < 0 or any(not 0 <= v < n for v in self.ports):
            raise ValueError("invalid order or port")
        if any(len(e) != 2 or any(not 0 <= v < n for v in e) for e in self.edges):
            raise ValueError("expected internal unweighted pairs")
        core = [(u,v) for u,v in self.edges if u not in self.ports and v not in self.ports]
        self.d = 2*len(self.ports) - n + 2*len(maximum(n,core))
        if self.d < 0 or not self.independent(frozenset()):
            self.d = -1

    def _kept(self, removed):
        return [i for i,(u,v) in enumerate(self.edges)
                if u not in removed and v not in removed]

    def independent(self, removed):
        """Is removed contained in some maximum exposure?"""
        if len(removed) > self.d or not removed <= self.ports:
            return False
        if len(removed) == self.d:
            return self.complete(removed) is not None
        # Cover all nonterminals. Optional terminals can go to private
        # positions in a clique, whose remaining vertices pair with each other.
        n = self.n
        rest = self.ports - removed
        k = len(rest) + ((n - len(self.ports)) % 2)
        aux = range(n,n+k)
        test = [self.edges[i] for i in self._kept(removed)]
        test.extend((v,x) for v in rest for x in aux)
        test.extend(combinations(aux,2))
        return 2*len(maximum(n+k,test)) == n + k - len(removed)

    def complete(self, exposed):
        """Witness for exactly this exposure, or None."""
        if (self.n - len(exposed)) % 2 or not exposed <= self.ports:
            return None
        ids = self._kept(exposed)
        witness = maximum(self.n,[self.edges[i] for i in ids])
        if 2*len(witness) != self.n - len(exposed):
            return None
        return tuple(ids[i] for i in witness)


def separates(shores, rows, target):
    """Can proper flats cover all previous tuples and miss the new one?"""
    if any(not s.independent(frozenset([x])) for s,x in zip(shores,target)):
        return False
    stack = [tuple(frozenset() for _ in shores)]
    while stack:
        sets = stack.pop()
        for row in rows:
            if all(s.independent(I | {v}) and v not in I
                   for s,I,v in zip(shores,sets,row)):
                for j,(s,I,v,x) in enumerate(zip(shores,sets,row,target)):
                    if x != v and s.independent(I | {v,x}):
                        stack.append(sets[:j]+(I | {v},)+sets[j+1:])
                break
        else:
            return True
    return False


def representatives(left, right, crossing):
    groups = {}
    ids = []
    if min(left.d,right.d) <= 0:
        return ids
    for i,(u,v,c) in enumerate(crossing):
        earlier = groups.setdefault(c,[])
        if separates((left,right),earlier,(u,v)):
            earlier.append((u,v))
            ids.append(i)
            assert len(earlier) <= left.d*right.d
    return ids


def spectrum(n1, edges1, n2, edges2, crossing):
    """Cost -> (crossing IDs, left internal IDs, right internal IDs)."""
    crossing = list(crossing)
    left = Shore(n1,edges1,(u for u,v,c in crossing))
    right = Shore(n2,edges2,(v for u,v,c in crossing))
    out = {}
    if min(left.d,right.d) < 0 or (n1+n2) % 2:
        return out
    keep = representatives(left,right,crossing)
    for t in range(n1%2, min(len(keep),left.d,right.d)+1,2):
        for ids in combinations(keep,t):
            a = frozenset(crossing[i][0] for i in ids)
            b = frozenset(crossing[i][1] for i in ids)
            if len(a) != t or len(b) != t:
                continue
            cost = sum(crossing[i][2] for i in ids)
            if cost in out:
                continue
            pa = left.complete(a)
            if pa is not None:
                pb = right.complete(b)
                if pb is not None:
                    out[cost] = ids,pa,pb
    return out


def _basis(shore, points):
    I = frozenset()
    for x in sorted(points):
        if shore.independent(I | {x}):
            I = I | {x}
    return I


def internal_representatives(shore, marked):
    """An inclusion-minimal set spanning all first-end neighborhoods.

    Both orientations are allowed. No induced matching parameter is needed
    as input. IDs refer to the original list of marked edges.
    """
    if shore.d < 2:
        return []
    groups = {}
    for i,(u,v,c) in enumerate(marked):
        if u != v:
            groups.setdefault(c,{}).setdefault((u,v),i)
            groups[c].setdefault((v,u),i)
    keep = set()
    for table in groups.values():
        neighbors = {}
        for x,y in table:
            neighbors.setdefault(x,set()).add(y)
        X = set(neighbors)
        for x in sorted(neighbors):
            for y in sorted(neighbors[x]):
                B = _basis(shore,(neighbors[y] & X) - {x})
                if shore.independent(B | {x}):
                    break
            else:
                X.remove(x)
        for x in sorted(X):
            for y in _basis(shore,neighbors[x]):
                keep.add(table[x,y])
    return sorted(keep)


def marked_spectrum(n, free, marked):
    """Cost -> (marked IDs, free IDs), including negative and zero costs."""
    marked = tuple(marked)
    shore = Shore(n,free,(x for u,v,c in marked if u != v for x in (u,v)))
    keep = internal_representatives(shore,marked)
    return _enumerate(shore,marked,keep)


def _enumerate(shore,marked,keep):
    out = {}
    for k in range(min(len(keep),shore.d//2)+1):
        for ids in combinations(keep,k):
            ports = frozenset(x for i in ids for x in marked[i][:2])
            if len(ports) != 2*k:
                continue
            cost = sum(marked[i][2] for i in ids)
            if cost not in out:
                rest = shore.complete(ports)
                if rest is not None:
                    out[cost] = ids,rest
    return out
