"""Rank-two tables from strictly increasing labels, with no gadget map.

See hidden.md. This module constructs the complete (very large) grid,
a single integer assignment for small orders and a practical field test.
No field zero by itself certifies a negative answer.
"""
from itertools import islice
from blind import _det,_row,shores
from response import _primes


def labels(n,prime,seed):
    """The hashing prime is independent of the determinant prime."""
    if not (0<=seed<prime and n>=1):
        raise ValueError('check seed, order and hashing field')
    cur=1
    out=[]
    for i in range(n):
        out.append((i+1)*prime+cur)
        cur=cur*seed%prime
    return out


def direction_prime(n,bound):
    if n<2 or n%2 or not isinstance(bound,int) or bound<1:
        raise ValueError('positive bound and even order expected')
    return next(_primes((n-1)*bound+2))


def grid(n,bound):
    """All certificates under the direction promise on simple graphs."""
    pi=direction_prime(n,bound)
    h=n//2
    limit=2*h*(n+1)*pi
    need=1+h*(2*n*n).bit_length()
    for p in islice(_primes(max(h,limit)+3),need):
        for seed in range(pi):
            for point in range(2,limit+3):
                for shift in range(h+1):
                    yield pi,seed,p,point,shift


def integer_assignment(n,bound,*,bit_cap=1000000):
    """One positive integer table as one vector and a scalar via coprime moduli.

    This is a proof-of-concept. The cap applies to a conservative estimate
    for the common modulus. The full construction is polynomial but costly.
    """
    pi=direction_prime(n,bound)
    h=n//2
    limit=2*h*(n+1)*pi
    shift=h*(2*n*n).bit_length()
    bound_bits=(limit+1)*shift
    if bit_cap is not None and pi*(2*bound_bits+4*pi)>bit_cap:
        raise ValueError('large theoretical table exceeds bit cap')
    # Only a single homogeneous coefficient needs to survive. All coordinates
    # may have the same nonzero scalar in a given residue ring.
    powers=[q**(1+bound_bits//(q.bit_length()-1))
            for q in islice(_primes(3),pi)]
    prefix=[1]
    for q in powers:
        prefix.append(prefix[-1]*q)
    after=1
    result=[0]*n
    for seed in reversed(range(pi)):
        cofactor=prefix[seed]*after
        for i,a in enumerate(labels(n,pi,seed)):
            result[i]+=cofactor<<(a*shift)
        after*=powers[seed]
    z=1<<(shift+n*max(result).bit_length())
    return z,result


def values(n,edges,pi,seed,p,point,shift):
    vec=[pow(point,a,p) for a in labels(n,pi,seed)]
    return [(1+shift*vec[u]*vec[v])%p for u,v,c in edges]


def probe(n,edges,r,pi,seed,p=1000003,point=2,shift=1):
    """Bipartite residue on raw edges only. Both pi and p must be prime."""
    es=list(edges)
    side,ok=shores(n,es)
    if p<=n//2 or n<2 or not 0<=r<=n//2:
        raise ValueError('check target, order and evaluation prime')
    if not ok:
        return dict(residue=0,calls=0,answer='no')
    size=[0,0]
    pos=[]
    for b in side:
        pos.append(size[b])
        size[b]+=1
    w=values(n,es,pi,seed,p,point,shift)
    data=[]
    for (u,v,c),a in zip(es,w):
        if side[u]:u,v=v,u
        data.append((pos[u],pos[v],c,a))
    degree=min(len({t[j] for t in data if t[2]}) for j in (0,1))
    if r>degree:
        return dict(residue=0,calls=0,answer='no')
    ans=0
    calls=0
    for y,a in _row(degree,r,p):
        if a:
            ans=(ans+a*_det(n//2,data,y,p))%p
            calls+=1
    return dict(residue=ans,calls=calls,answer='yes' if ans else 'unknown')
