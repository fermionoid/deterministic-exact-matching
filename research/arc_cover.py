"""Round the negative directed cycle *arc* covering LP.

The graph has n vertices numbered 0,...,n-1 and physical arcs (u,v,c)
with integral c <= 1. Arbitrary negative costs are allowed. No LP solver
is required. See arc-cover.md for the proof and scope.
"""
from collections import Counter
from fractions import Fraction

from negative_cover import _components, _layers


def _check(n, edges):
    if not isinstance(n, int) or n < 0:
        raise ValueError("nonnegative integer order required")
    if any(not all(isinstance(i, int) for i in (u, v, c))
           or not (0 <= u < n and 0 <= v < n and c <= 1) for u, v, c in edges):
        raise ValueError("check endpoints and integral upper bound on costs")


def _potential(n, edges, costs, killed):
    """Feasible integer labels, or None on a negative cycle."""
    p = [0]*n
    for _ in range(n):
        changed = False
        for i, (u, v, _) in enumerate(edges):
            if i not in killed and p[v] > p[u]+costs[i]:
                p[v] = p[u]+costs[i]
                changed = True
        if not changed:
            return p
    return None if n else []


def check_certificate(n, arcs, out):
    """Linear-time check of the original graph after deleting physical IDs."""
    p = out['potential']
    killed = set(out['deleted'])
    return (len(p)==n and all(type(a) is int for a in p)
            and len(killed)==len(out['deleted'])
            and all(type(e) is int and 0 <= e < len(arcs) for e in killed)
            and all(i in killed or p[v]-p[u] <= w
                    for i,(u,v,w) in enumerate(arcs)))


def lightest(n, arcs, mass):
    """Minimize nonnegative arc mass over negative vertex-simple cycles.

    At most n steps suffice. Capping very negative costs at -n preserves
    negativity of every simple cycle and gives a polynomial DP range.
    """
    _check(n, arcs)
    if len(mass)!=len(arcs) or any(x<0 for x in mass):
        raise ValueError('expected nonnegative arc masses')
    adj = [[] for _ in range(n)]
    for e,(u,v,c) in enumerate(arcs):
        adj[u].append((e,v,max(-n,c)))
    best = None
    for s in range(n):
        table = {(s,0):(0,())}
        for step in range(1,n+1):
            nxt = {}
            for (u,g),(val,seq) in table.items():
                for e,v,w in adj[u]:
                    if v<s:
                        continue
                    total = val+mass[e]
                    if best is not None and (total,step)>=best[:2]:
                        continue
                    key = (v,g+w)
                    if v==s and g+w<0:
                        best = (total,step,seq+(e,))
                    elif key not in nxt or total<nxt[key][0]:
                        nxt[key] = total,seq+(e,)
            table = nxt
            if not table:
                break
    if best is None:
        return None
    cost,steps,cycle = best
    if (len({arcs[e][0] for e in cycle})!=steps or
        any(arcs[i][1]!=arcs[j][0] for i,j in zip(cycle,cycle[1:]+cycle[:1]))
        or sum(arcs[e][2] for e in cycle)>=0):
        raise ArithmeticError("bad negative walk")
    return cost,cycle


def fractional(n, arcs):
    """A deterministic constant-factor upper bound on the fractional LP."""
    _check(n, arcs)
    m = len(arcs)
    z = [1]*m
    best = None
    if not m:
        return [],1
    for _ in range(2*m*m.bit_length()):
        result = lightest(n,arcs,z)
        if result is None:
            return [0]*m,1
        d,path = result
        if best is None or sum(z)*best[1] < sum(best[0])*d:
            best = z[:],d
        for i in path:
            z[i] *= 2
    x,d = best
    return [min(v,d) for v in x],d


def _boundary(part, out, back, radius):
    """Find a far pair, then a layer with few crossing positions."""
    for u in sorted(part):
        f = _layers(u,part,out)
        if len(f)<=2*radius+1:
            continue
        v = f[-1][0]
        b = _layers(v,part,back)
        reverse = sum(map(len,b[:radius+1])) < sum(map(len,f[:radius+1]))
        layers = b if reverse else f
        size = 0
        best = None
        for i in range(radius):
            size += len(layers[i])
            product = len(layers[i])*len(layers[i+1])
            if best is None or product*best[1]<best[0]*size:
                best = product,size,i
        product,size,i = best
        if product*radius*radius > 2*len(part)*size or 2*size>len(part):
            raise ArithmeticError('layer charge')
        inside = set().union(*layers[:i+1])
        return inside,reverse
    return None


def separate(n, edges, skip, radius):
    """Delete arcs so surviving strong components have hop diameter <= 2r.

    After a cut we process the two disjoint induced sides independently.
    There is no need to mutate the adjacency lists used by other sides.
    """
    if not isinstance(radius,int) or radius<1:
        raise ValueError('positive integer radius required')
    out = [[] for _ in range(n)]
    back = [[] for _ in range(n)]
    for i,(u,v,c) in enumerate(edges):
        if i not in skip:
            out[u].append(v)
            back[v].append(u)
    pending = list(_components(range(n),out,back))
    removed = set()
    sizes = []
    while pending:
        part = pending.pop()
        cut = _boundary(part,out,back,radius)
        if cut is None:
            continue
        a,rev = cut
        b = part-a
        left,right = (b,a) if rev else (a,b)
        new = {i for i,(u,v,c) in enumerate(edges)
               if i not in skip and u in left and v in right}
        if not new or new & removed:
            raise ArithmeticError('expected a fresh nonempty cut')
        removed.update(new)
        sizes.append((len(part),len(a),len(new)))
        for block in (a,b):
            pending.extend(_components(block,out,back))
    return removed,sizes


def rounded(n, arcs, x, d, *, radius=None, verify=True):
    """Round rational masses x_i/d. The optional trusted-cover mode skips DP.

    Feasibility of the arc cover and its size bound are always checked.
    In trusted mode the caller supplies the fractional feasibility proof.
    """
    edges = list(arcs)
    _check(n,edges)
    if (len(x)!=len(edges) or type(d) is not int or d<1
            or any(type(t) is not int or t<0 for t in x)):
        raise ValueError('expected nonnegative integer numerators')
    weights = [c for _,_,c in edges]
    mu = max(Counter((u,v) for u,v,_ in edges).values(), default=1)
    p = _potential(n,edges,weights,set())
    if p is not None:
        return dict(deleted=[],potential=p,radius=1,volume=0,cap=0,
                    heavy=0,layers=0,rounding=0,splits=0,shift=0)
    if verify:
        best = lightest(n,edges,x)
        if best is None or best[0]<d:
            raise ValueError('the proposed fractional cover misses a cycle')
    X = sum(x)
    if X<d:
        raise ValueError('insufficient total mass')
    def bound(r):
        return ((4*r+1)*X)//d+2*mu*n*n//(r*r)
    r = radius if radius is not None else min(range(1,n+1),key=bound)
    if not isinstance(r,int) or r<=0:
        raise ValueError('positive integer radius required')
    heavy = {i for i,t in enumerate(x) if (4*r+1)*t>d}
    cuts,log = separate(n,edges,heavy,r)
    if len(cuts)*r*r>2*mu*n*n:
        raise ArithmeticError('total separator charge')
    removed = heavy | cuts
    # Arcs between the remaining components can never be on a cycle.
    # Charging a rounded inequality on such an arc is unnecessary.
    out = [[] for _ in range(n)]
    back = [[] for _ in range(n)]
    for i,(u,v,c) in enumerate(edges):
        if i not in removed:
            out[u].append(v)
            back[v].append(u)
    part = {u:j for j,C in enumerate(_components(range(n),out,back)) for u in C}
    internal = {i for i,(u,v,_) in enumerate(edges)
                if i not in removed and part[u]==part[v]}
    skip = set(range(len(edges)))-internal
    p = _potential(n,edges,[d*w+(4*r+1)*t for w,t in zip(weights,x)],skip)
    if p is None:
        raise ArithmeticError('negative adjusted cycle')
    # Only the fractional parts of the potentials determine breakpoints.
    best = None
    for h in sorted({0}|{(-v)%d for v in p}):
        labels = [(v+h)//d for v in p]
        fail = {i for i,(u,v,c) in enumerate(edges) if i in internal
                and labels[v]-labels[u]>c}
        if best is None or len(fail)<len(best[0]):
            best = fail,labels,h
    fail,labels,h = best
    if len(fail)*d>(4*r+1)*sum(x[i] for i in internal):
        raise ArithmeticError('rounding charge')
    labels = _potential(n,edges,weights,removed | fail)
    if labels is None:
        raise ArithmeticError('remaining negative cycle')
    result = dict(deleted=sorted(removed|fail),potential=labels,radius=r,
                  volume=str(Fraction(X,d)),cap=min(len(edges),bound(r)),
                  heavy=len(heavy),layers=len(cuts),rounding=len(fail),
                  splits=len(log),shift=h)
    if len(result['deleted'])>result['cap'] or not check_certificate(n,edges,result):
        raise ArithmeticError('certificate')
    return result


def prune(n, arcs, certificate):
    """Optional final pass. Restore every arc whose reinsertion is harmless."""
    arcs = list(arcs)
    _check(n,arcs)
    if not check_certificate(n,arcs,certificate):
        raise ValueError('invalid initial certificate')
    ids = set(certificate['deleted'])
    labels = certificate['potential']
    costs = [c for u,v,c in arcs]
    for e in sorted(ids):
        ids.remove(e)
        p = _potential(n,arcs,costs,ids)
        if p is None:
            ids.add(e)
        else:
            labels = p
    return dict(deleted=sorted(ids),potential=labels,cap=certificate['cap'])


def solve(n, arcs, *, minimal=True):
    """Return deleted indices and a directly checkable integer potential."""
    edges = list(arcs)
    x,d = fractional(n,edges)
    out = rounded(n,edges,x,d,verify=False)
    return prune(n,edges,out) if minimal else out


def layers(s,t,width):
    """A simple regular cyclic graph and an optimal fractional arc cover."""
    if s<2 or t<1 or width*width<s*t or width<1:
        raise ValueError('need s>=2, t>=1 and width^2>=s*t')
    n=6*s*width
    arcs=[]
    x=[]
    for j in range(6*s):
        for a in range(width):
            for b in range(width):
                special = j%3==0 and a*width+b<t
                c = -1 if special else int(j%6==1)
                arcs.append((j*width+a,((j+1)%(6*s))*width+b,c))
                x.append(int(special))
    return n,arcs,x,s+1
