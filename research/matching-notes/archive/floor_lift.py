"""Polynomial floor-lift certificate search on bipartite red/blue graphs.

Call search(n,edges,r) with 0..n-1 on each shore and triples (i,j,red).
The result is (Result, Certificate or None); an inconclusive search means
"undecided". A NO with a Certificate can be checked by verify().
With narrow=True, search for the strict width < 1/3 criterion only.
"""
from dataclasses import dataclass
from math import gcd

from one_hit import Result
from threshold_lattice import _optimal, _paths


@dataclass(frozen=True)
class Certificate:
    p: int
    q: int
    offset: int
    weights: tuple
    low: int
    high: int


def _check(n, edges, r):
    if not isinstance(n,int) or n < 0 or not isinstance(r,int):
        raise ValueError("invalid sizes")
    if any(not(isinstance(u,int) and isinstance(v,int) and 0<=u<n and
               0<=v<n and isinstance(c,int) and c in (0,1)) for u,v,c in edges):
        raise ValueError("invalid edge")


def _extremes(n, edges, r, p, q, offset, weights):
    costs = [(u,v,p*c-q*b) for (u,v,c),b in zip(edges,weights)]
    shift = -p*r-q*offset
    for s in (1,-1):
        match = _optimal(n,[(u,v,s*c) for u,v,c in costs])
        if match is None:
            return
        yield shift+sum(costs[e][2] for e in match), match


def verify(n, edges, r, cert, *, narrow=False):
    edges = tuple(edges)
    _check(n,edges,r)
    if not isinstance(cert,Certificate):
        return False
    p,q,b = cert.p,cert.q,cert.weights
    if not all(isinstance(x,int) for x in (p,q,cert.offset,*b)):
        return False
    if len(b)!=len(edges) or q<=0:
        return False
    vals = [v for v,_ in _extremes(n,edges,r,p,q,cert.offset,b)]
    return (vals == [cert.low,cert.high] and 0<cert.low<=cert.high<q
            and (not narrow or 3*(cert.high-cert.low)<q))


def _recipes(n, edges, base, r):
    """Record the signed lists of cycle flips used for each lifted edge."""
    owner = {edges[e][1]:u for u,e in enumerate(base)}
    # We only need some simple paths, so use unit lengths.
    arcs = [(u,owner[v],1,i) for i,(u,v,_) in enumerate(edges) if base[u]!=i]
    z0 = sum(edges[i][2] for i in base)-r
    samples = {z0:base}
    def split(root, walk):
        trace, stack, pos = [root], [], {root:0}
        result = []
        for e in walk:
            u,v,_ = edges[e]
            assert u==trace[-1]
            dest = owner[v]
            stack.append(e)
            if dest not in pos:
                pos[dest] = len(trace)
                trace.append(dest)
                continue
            k = pos[dest]
            cycle = stack[k:]
            z = z0+sum(edges[i][2]-edges[base[edges[i][0]]][2] for i in cycle)
            result.append(z)
            if z not in samples:
                matching = list(base)
                for i in cycle:
                    matching[edges[i][0]] = i
                samples[z] = tuple(matching)
            for x in trace[k+1:]:
                del pos[x]
            del trace[k+1:]
            del stack[k:]
        assert not stack and trace==[root]
        return tuple(result)

    done = set()
    recipes = [((),())]*len(edges)
    for root in range(n):
        if root in done:
            continue
        out = _paths(n,arcs,root)
        back = _paths(n,arcs,root,True)
        component = out.keys() & back.keys()
        done.update(component)
        loops = {v:split(root,out[v]+back[v]) for v in component}
        for u,v,_,e in arcs:
            if u in component and v in component:
                recipes[e] = (split(root,out[u]+(e,)+back[v]),loops[v])
    return z0, samples, recipes


def _fractions(n, narrow):
    bound = (6 if narrow else 2)*n
    for p in range(1,bound):
        for q in range(p+1,bound+1):
            if gcd(p,q)==1:
                yield p,q


def search(n, edges, r, *, narrow=False):
    edges = tuple(edges)
    _check(n,edges,r)
    if not 0<=r<=n:
        return Result("NO",reason="range"),None
    base = _optimal(n,edges)
    if base is None:
        return Result("NO",reason="no perfect matching"),None
    if n==0:
        return Result("YES",reason="empty"),None
    high = _optimal(n,[(u,v,-c) for u,v,c in edges])
    z0, samples, recipes = _recipes(n,edges,base,r)
    z1 = sum(edges[e][2] for e in high)-r
    samples[z1] = high
    if 0 in samples:
        return Result("YES",samples[0]),None
    probes = 0
    for p,q in _fractions(n,narrow):
        rem = [(p*z)%q for z in samples]
        if 0 in rem or (narrow and 3*(max(rem)-min(rem))>=q):
            continue
        offset = (p*z0)//q
        delta = {z:(p*z)//q-offset for z in samples}
        def total(walk):
            return sum(delta[z] for z in walk)
        weights = tuple(total(pos)-total(neg) for pos,neg in recipes)
        probes += 1
        (lo,A),(hi,B) = _extremes(n,edges,r,p,q,offset,weights)
        if 0<lo<=hi<q and (not narrow or 3*(hi-lo)<q):
            cert = Certificate(p,q,offset,weights,lo,hi)
            return Result("NO",probes=probes,reason="affine floor"),cert
        for witness in (A,B):
            z = sum(edges[i][2] for i in witness)-r
            if z==0:
                return Result("YES",witness,probes),None
            samples[z] = witness
    return Result("undecided",probes=probes),None


def _test():
    from fractions import Fraction
    from itertools import product
    from random import Random
    from verify_threshold_lattice import all_samples

    def affine(samples, p, q, m, r):
        # Direct rational consistency check on the full list of matchings.
        basis = {}
        for w,M in samples:
            x = [int(i in M) for i in range(m)]+[1,p*(w-r)//q]
            for j in range(m+1):
                if not x[j]:
                    continue
                if j not in basis:
                    basis[j] = x
                    break
                b = basis[j]
                x = [b[j]*a-x[j]*c for a,c in zip(x,b)]
            else:
                if x[-1]:
                    return False
        return True

    def brute(n, edges, samples, r, narrow):
        if not samples:
            return True
        costs = set(w-r for w,_ in samples)
        if 0 in costs:
            return False
        # Examine actual cell midpoints, independently of _fractions.
        limit = (3 if narrow else 1)*n
        cuts = sorted({Fraction(p,q) for q in range(1,limit+1)
                       for p in range(q+1)})
        for a,b in zip(cuts,cuts[1:]):
            c = (a+b)/2
            p,q = c.numerator,c.denominator
            resid = [(p*z)%q for z in costs]
            if min(resid)==0 or (narrow and 3*(max(resid)-min(resid))>=q):
                continue
            if affine(samples,p,q,len(edges),r):
                return True
            assert not narrow
        return False

    counts = {}
    def check(n,edges):
        samples = all_samples(n,edges)
        for r in range(n+1):
            for narrow in (False,True):
                res,cert = search(n,edges,r,narrow=narrow)
                assert (res.status=="NO")==brute(n,edges,samples,r,narrow), (n,edges,r,res)
                if res.status=="YES":
                    assert (r,res.witness) in samples
                if cert is not None:
                    assert verify(n,edges,r,cert,narrow=narrow)
                counts[res.status] = counts.get(res.status,0)+1

    check(0,[])
    for c in product((None,0,1),repeat=4):
        check(2,[(i//2,i%2,x) for i,x in enumerate(c) if x is not None])
    rng = Random(3232)
    for n in range(3,7):
        for _ in range(80):
            edges = [(u,u,rng.randrange(2)) for u in range(n)]
            edges += [(rng.randrange(n),rng.randrange(n),rng.randrange(2))
                      for _ in range(rng.randrange(1,n*2+1))]
            check(n,edges)
    print("comparisons",sum(counts.values()),counts)
    for s,b,L,q in [(6,3,1,0),(12,3,1,0),(10,11,3,5)]:
        edges = [(b*i+u,b*((i+j)%s)+v,int(j and not(i==0 and u==v<L)))
                 for i in range(s) for u in range(b) for v in range(b)
                 for j in (0,1)]
        r = s*q+4
        res,cert = search(s*b,edges,r,narrow=True)
        assert res.status=="NO" and verify(s*b,edges,r,cert,narrow=True)
        print("layers",s,"width",b,"target",r,"slope",cert.p,cert.q,
              "residues",cert.low,cert.high)


if __name__=="__main__":
    _test()
