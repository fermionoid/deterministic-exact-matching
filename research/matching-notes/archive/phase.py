"""Integer phase certificates over Z/2**k. Only the standard library is used."""
from itertools import combinations

from orientation import crosses, pair_key
from one_hit import Result, probe


def add_scaled(x, y, scale, modulus):
    """In-place x <- x + scale*y for sparse dictionaries; x and y distinct."""
    if scale:
        for i,a in y.items():
            b = (x.get(i,0)+scale*a) % modulus
            if b:
                x[i] = b
            else:
                x.pop(i,None)


def reduce_block(rows, target, first, modulus):
    """Eliminate columns >=first. Retain all relations on lower columns."""
    rows = [{i:a%modulus for i,a in row.items() if a%modulus} for row in rows]
    target = None if target is None else dict(target)
    while True:
        v = modulus
        for p,row in enumerate(rows):
            for j,a in row.items():
                if j >= first and (a & -a) < v:
                    v,k,pivot = a & -a,j,p
                    if v == 1:
                        break
            if v == 1:
                break
        if v == modulus:
            if target is not None and any(j>=first for j in target):
                target = None
            return [r for r in rows if r], target
        old = rows.pop(pivot)
        basis = {}
        add_scaled(basis,old,pow(old[k]//v,-1,modulus),modulus)
        if target is not None:
            if target.get(k,0)%v:
                target = None
            else:
                add_scaled(target,basis,-(target.get(k,0)//v),modulus)
        for row in rows:
            if k in row:
                add_scaled(row,basis,-(row[k]//v),modulus)
        if v != 1:
            # Multiples that annihilate the pivot may still constrain low terms.
            extra = {}
            add_scaled(extra,basis,modulus//v,modulus)
            if extra:
                rows.append(extra)


def leaf_failure(n,edges,removed):
    """A forced-leaf reduction, only a sufficient test for infeasibility."""
    alive = set(range(n))-set(removed)
    while alive:
        neighbors = {u:set() for u in alive}
        for u,v,_ in edges:
            if u in alive and v in alive:
                neighbors[u].add(v)
                neighbors[v].add(u)
        if any(not row for row in neighbors.values()):
            return True
        u = next((i for i,row in neighbors.items() if len(row)==1),None)
        if u is None:
            return False
        alive -= {u,*neighbors[u]}
    return False


def certificate(n,edges,r,h,exponent):
    """Return ('NO',None), ('undecided',None) or ('phase',edge residues)."""
    m = len(edges)
    modulus = 1 << exponent

    def pair(i,j):
        if i==j:
            return i+1
        if i>j:
            i,j = j,i
        return m+1+j*(j-1)//2+i

    incident = [[] for _ in range(n)]
    red = []
    for i,(u,v,c) in enumerate(edges):
        incident[u].append(i)
        incident[v].append(i)
        if c:
            red.append(i)
    best = {}
    for i,j in combinations(range(m),2):
        key = pair_key(edges[i],edges[j])
        if key is not None:
            best[key] = min(h[i]+h[j],best.get(key,h[i]+h[j]))
    zero, target = set(), {}
    for i,j in combinations(range(m),2):
        key = pair_key(edges[i],edges[j])
        if (key is None or h[i]+h[j]>best[key] or leaf_failure(n,edges,key[0])):
            zero.add(pair(i,j))
        elif crosses(edges[i],edges[j]):
            target[pair(i,j)] = modulus//2
    rows = []
    for subset,b in [(ids,1) for ids in incident]+[(red,r)]:
        rows.append({0:-b, **{i+1:1 for i in subset}})
        for j in range(m):
            row = {pair(i,j):1 for i in subset if pair(i,j) not in zero}
            row[j+1] = row.get(j+1,0)-b
            rows.append(row)
    rows.append({0:-r*(r-1)//2,
                 **{pair(i,j):1 for i,j in combinations(red,2) if pair(i,j) not in zero}})
    affine, result = reduce_block(rows,target,m+1,modulus)
    constants, _ = reduce_block(affine,None,1,modulus)
    if constants:
        return "NO",None
    if result is None:
        return "undecided",None
    return "phase",[result.get(i+1,0) for i in range(m)]


def solve_phase(n,edges,r,h=None,exponent=4):
    """The chosen modulus controls certificate strength, never soundness."""
    edges = [tuple(e) for e in edges]
    h = [0]*len(edges) if h is None else list(h)
    if (not isinstance(n,int) or n<0 or not isinstance(r,int)
            or not isinstance(exponent,int) or exponent<1
            or len(h)!=len(edges) or any(not isinstance(x,int) or x<0 for x in h)
            or any(not (0<=u<n and 0<=v<n and u!=v and c in (0,1)) for u,v,c in edges)):
        raise ValueError("invalid input")
    N = n//2
    if n%2 or not 0<=r<=N:
        return Result("NO",reason="range")
    if not n:
        return Result("YES",reason="empty graph")
    status, phases = certificate(n,edges,r,h,exponent)
    if status != "phase":
        why = "inconsistent modular constraints" if status=="NO" else "missing phase certificate"
        return Result(status,reason=why)
    # If two h-minimal matchings have equal rounded sum, their actual phase
    # difference is <1/4, so their Pfaffian signs agree.
    scores = [(4*N*N+1)*x+((4*N*a)>>exponent) for x,a in zip(h,phases)]
    M = probe(n,edges,r,scores)
    if M is None:
        return Result("NO",probes=1,reason="phase certificate")
    return Result("YES",M,1,"phase certificate")
