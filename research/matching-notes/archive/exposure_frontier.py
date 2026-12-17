"""Section 90: polynomial identity tests by the columns crossing a row cut.

Use exposed determinant products, without generating whole formal polynomials.
Worst case still exponential. The chosen row order affects only running time.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd

if __package__:
    from .exposure import Shore, _enumerate
    from .exposure_network import network
    from .exposure_wedge import reduce_system
else:
    from exposure import Shore, _enumerate
    from exposure_network import network
    from exposure_wedge import reduce_system


def _new_basis_vector(row,basis):
    """Store an integer echelon row. Retain the unmodified input externally."""
    row = {k:a for k,a in row.items() if a}
    while row:
        pivot = min(row)
        if pivot not in basis:
            basis[pivot] = row
            return True
        old = basis[pivot]
        a,b = row[pivot],old[pivot]
        row = {k:b*row.get(k,0)-a*old.get(k,0) for k in row.keys()|old.keys()}
        factor = 0
        for z in row.values():
            factor = gcd(factor,z)
        row = {k:a//factor for k,a in row.items() if a}
    return False


def _inversions(order):
    k = sum(x>y for i,x in enumerate(order) for y in order[i+1:])
    return (-1)**k


def _terms(edges,pairs):
    """Expand just the small minor. Each factor is (Cramer column, coordinate)."""
    terms = Counter()
    for perm in permutations(range(len(edges))):
        sign = _inversions(perm)
        for flip in product(range(2),repeat=len(edges)):
            term = []
            for j,(x,y) in enumerate(edges):
                a,b = pairs[perm[j]]
                if flip[j]:
                    a,b = b,a
                term.extend(((x,a),(y,b)))
            terms[tuple(sorted(term))] += sign*(-1)**sum(flip)
    return {term:c for term,c in terms.items() if c}


class Frontier:
    def __init__(self,sources,free,rules,order=None):
        self.sources,self.free,self.rules = tuple(sources),free,rules
        W = set(sources)|set(free)|set(rules)
        self.order = tuple(sorted(W) if order is None else order)
        if len(self.order)!=len(W) or set(self.order)!=W:
            raise ValueError("expected a permutation of the equation vertices")
        self.d = len(sources)
        self.index = {v:j for j,v in enumerate(self.order)}
        self.future = [0]
        self.needed = []
        for v in self.order:
            self.needed.append(sum(1<<self.index[u] for u in (v,*rules.get(v,()))))
        for bits in reversed(self.needed):
            self.future.append(self.future[-1] | bits)
        self.future.reverse()
        self.width = past = 0
        for i,bits in enumerate(self.needed):
            past |= bits
            self.width = max(self.width,bin(past & self.future[i+1]).count('1'))

    def nonzero(self,terms):
        # A state records the initial term and used column masks of its factors.
        # On a fixed factor, all past columns with no future occurrence must
        # already be used. The changed Cramer column is exempt from this test.
        if not terms:
            return False
        t = len(next(iter(terms)))
        vectors = [{(term,(0,)*t):a for term,a in terms.items()}]
        allbits = (1<<len(self.order))-1
        for i,v in enumerate(self.order):
            old_only = allbits ^ self.future[i+1]

            @lru_cache(None)
            def steps(factor,used):
                vertex,j = factor
                target = self.index[vertex]
                opts = []
                if v != vertex:
                    opts.append((self.index[v],0,1))
                for h,u in enumerate(self.rules.get(v,())):
                    if u!=vertex:
                        opts.append((self.index[u],h+1,-1))
                if v in self.free:
                    opts.append((target,j+1,1))
                elif v==self.sources[j]:
                    opts.append((target,0,1))
                keep = []
                for col,label,sgn in opts:
                    bit = 1<<col
                    if used & bit or old_only & ~(used|bit|(1<<target)):
                        continue
                    if bin(used >> col).count('1')%2:
                        sgn = -sgn
                    keep.append((used|bit,label,sgn))
                return keep

            actual,basis = [],{}
            for vector in vectors:
                candidates = defaultdict(Counter)
                for (term,masks),value in vector.items():
                    opts = [steps(f,m) for f,m in zip(term,masks)]
                    for transition in product(*opts):
                        letter = tuple(sorted(a for m,a,s in transition if a))
                        state = term,tuple(m for m,a,s in transition)
                        x = value
                        for m,a,s in transition:
                            x *= s
                        candidates[letter][state] += x
                for row in candidates.values():
                    if _new_basis_vector(row,basis):
                        actual.append({k:a for k,a in row.items() if a})
            steps.cache_clear()
            vectors = actual
            if not vectors:
                return False
        return any(sum(row.values()) for row in vectors)

    def independent(self,edges):
        coords = list(combinations(range(self.d),2))
        if len(edges)>len(coords):
            return False
        return any(self.nonzero(_terms(edges,minor))
                   for minor in combinations(coords,len(edges)))


def table(shore,marked,order=None):
    if shore.d < 2:
        return []
    sources,rules0 = network(shore)
    free,rules = reduce_system(sources,rules0)
    F = Frontier(sources,free,rules,order)
    groups = {}
    ids = []
    for e,(x,y,c) in enumerate(marked):
        if x==y:
            continue
        previous = groups.setdefault(c,[])
        if F.independent(previous+[(x,y)]):
            previous.append((x,y))
            ids.append(e)
    return ids


def solve(n,free_edges,marked,order=None):
    marked = list(marked)
    shore = Shore(n,free_edges,(x for a,b,c in marked if a!=b for x in (a,b)))
    return _enumerate(shore,marked,table(shore,marked,order))
