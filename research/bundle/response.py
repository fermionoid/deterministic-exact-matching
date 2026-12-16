"""Univariate tests for a factored perturbation of an exact Pfaffian layer.

See response.md. Standard library only. Bare exhaustion of a capped prefix
is inconclusive. Coefficients modulo p are used for the individual tests.
"""
from functools import lru_cache
from itertools import islice
from math import isqrt
from palette import _input


def codes(edges, degree):
    """Monge product first, bounded-degree tie-breaking powers second.

    A zero boundary skips all tie breakers, suitable for dense minors alone.
    Edge IDs are fixed physical positions. The main term uses vertex IDs.
    """
    if not isinstance(degree, int) or degree < 0:
        raise ValueError('expected a nonnegative degree bound')
    m = len(edges)
    base = 1 + degree * max(m, 1)**degree
    tie = [sum(i**j * base**(j-1) for j in range(1, degree+1)) for i in range(m)]
    big = 1 + len({x for e in edges for x in e[:2]}) * max(tie, default=0)
    return [big*(u+1)*(v+1) + a for (u,v,_),a in zip(edges,tie)]


def _primes(start):
    x = max(3, start | 1)
    while True:
        if all(x % d != 0 for d in range(3, isqrt(x)+1, 2)):
            yield x
        x += 2


def tables(n, edges, degree=1, centre=None):
    """Generate (p, centre + shift*direction mod p, base point, shift).

    The alphabet here is unrestricted. See the small-alphabet construction
    for a separate size reduction on the bounded-degree class.
    """
    es = _input(n, edges)
    m = len(es)
    h = n//2
    c = (1,)*m if centre is None else tuple(centre)
    if len(c) != m or any(x not in (-1,1) for x in c):
        raise ValueError('supply one orientation sign per physical edge')
    label = codes(es, degree)
    d = h * max(label, default=1)
    # More primes than the bit length of a coefficient after substitution.
    count = 1 + h * (1 + max(1,m).bit_length())
    for p in islice(_primes(max(d+3, h+2)), count):
        yield p, c, 0, 0
        for a in range(2, d+3):
            row = [pow(a,l,p) for l in label]
            for t in range(1, h+1):
                yield p, tuple((x+t*y)%p for x,y in zip(c,row)), a, t


def pfaffian(a, p):
    """Skew Schur elimination in a prime field. Consume the matrix."""
    n = len(a)
    pf = 1
    for i in range(0, n, 2):
        j = i+1
        if not a[i][j]:
            k = next((k for k in range(j+1, n) if a[i][k]), None)
            if k is None:
                return 0
            a[j],a[k] = a[k],a[j]
            for row in a:
                row[j],row[k] = row[k],row[j]
            pf = -pf
        x = a[i][j]
        pf = pf*x % p
        inv = pow(x,-1,p)
        u,v = a[i],a[j]
        js = [k for k in range(j+1,n) if u[k] or v[k]]
        for pos,r in enumerate(js):
            y,z = inv*u[r]%p, inv*v[r]%p
            for k in js[pos+1:]:
                val = (a[r][k] - y*v[k] + z*u[k]) % p
                a[r][k] = val
                a[k][r] = (-val) % p
    return pf


@lru_cache(maxsize=12)
def _interpolation(h,p):
    """Columns are Lagrange polynomials on the nodes 0,...,h."""
    if p<=h:
        raise ValueError('need p > h')
    prod = [1]
    for j in range(h+1):
        nxt = [0]*(len(prod)+1)
        for k,a in enumerate(prod):
            nxt[k] -= j*a
            nxt[k+1] += a
        prod = [a%p for a in nxt]
    cols = []
    for j in range(h+1):
        q = [0]*(h+1)
        x = prod[-1]
        for k in range(h,-1,-1):
            q[k] = x
            x = (x*j+prod[k])%p
        den = 0
        for a in reversed(q):
            den = (den*j+a)%p
        inv = pow(den,-1,p)
        cols.append(tuple(x*inv%p for x in q))
    return tuple(zip(*cols))


def interpolate(values,p):
    return [sum(x*y for x,y in zip(row,values))%p
            for row in _interpolation(len(values)-1,p)]


def _coeff(vertices, es, w, target, p, keep=None):
    n = len(vertices)
    h = n//2
    if n%2 or target<0 or target>h:
        return 0
    if not n:
        return 1
    indices = {v:i for i,v in enumerate(vertices)}
    pos = []
    for i,(a,b,c) in enumerate(es):
        u,v = indices.get(a),indices.get(b)
        if u is None or v is None or (u==0 and keep is not None and i not in keep):
            continue
        pos.append((u,v,c,w[i]))
    total=0
    for z,weight in enumerate(_interpolation(h,p)[target]):
        if not weight:
            continue
        mat = [[0]*n for _ in vertices]
        for u,v,c,x in pos:
            new = (mat[u][v]+(x*z if c else x))%p
            mat[u][v],mat[v][u] = new,(-new)%p
        total += weight*pfaffian(mat,p)
    return total%p


def _recover(n, es, w, target, p):
    live = list(range(n))
    r = target
    chosen = []
    while live:
        options = [e for e,(u,v,_) in enumerate(es) if u==live[0] and v in live and w[e]%p]
        if not options:
            raise ArithmeticError("inconsistent nonzero coefficient")
        while len(options)>1:
            s = len(options)//2
            if _coeff(live,es,w,r,p,set(options[:s])):
                options = options[:s]
            else:
                options = options[s:]
        i = options[0]
        a,b,c = es[i]
        chosen.append(i)
        live = [v for v in live if v not in (a,b)]
        r -= c
    if r or sorted(v for e in chosen for v in es[e][:2])!=list(range(n)):
        raise ArithmeticError("invalid physical witness")
    return sorted(chosen)


def probe(n, edges, target, *, degree=1, centre=None, limit=8, recover=True):
    """A positive answer is unconditional. Never use a zero as a certificate.

    limit=None requests the full theoretical list, possibly very large.
    Exhaustion implies absence only under the stated factorization promise.
    """
    es = _input(n, edges)
    if not isinstance(target, int):
        raise ValueError('integer target required')
    if limit is not None and (not isinstance(limit,int) or limit<1):
        raise ValueError('positive cap or None required')
    if n%2 or not (0<=target<=n//2) or n>2*len(es):
        return dict(answer='no', reason='size', tests=0)
    seq = tables(n,es,degree,centre)
    tests = 0
    for p,w,a,t in seq:
        tests += 1
        val = _coeff(list(range(n)), es, w, target, p)
        if val:
            info = dict(answer='yes',tests=tests,prime=p,base=a,shift=t,residue=val)
            if recover:
                info['matching'] = _recover(n,es,w,target,p)
            return info
        if limit is not None and tests>=limit:
            break
    else:
        return dict(answer='unknown', tests=tests, reason='exhausted', complete=True)
    return dict(answer='unknown', tests=tests, reason='cap', complete=False)
