"""Symmetric low-rank Pfaffian multipliers based only on vertex labels.

See rank-table.md. Let a be a list of distinct positive integers. This
produces 1 + z sum_{i=1}^{k-1} T^(i*(a_u+a_v)). It uses no cell layout.
"""
from math import isqrt
from blind import shores,_det
from response import _primes,interpolate


def labels(n,sidon=False):
    if not sidon:
        return list(range(1,n+1))
    return [(2*n*n+1)*x+x*x for x in range(1,n+1)]


def weights(n,edges,k,*,p,point=2,shift=1,sidon=False):
    if k<1:
        raise ValueError('positive rank cap required')
    a=labels(n,sidon)
    def evaluate(s):
        y=pow(point,s,p)
        cur=0
        for _ in range(k-1):
            cur=y*(cur+1)%p
        return (1+shift*cur)%p
    sums=[a[u]+a[v] for u,v,c in edges]
    by_sum={s:evaluate(s) for s in set(sums)}
    return [by_sum[s] for s in sums]


def grid(n,k,*,sidon=False):
    """Theoretical complete list of (prime, point, shift) under the promise.
    One triple specifies all unordered pairs even before learning the input.
    The full polynomial loop can be far too expensive in practice.
    """
    if k<1 or n<2 or n%2:raise ValueError("check n and k")
    h=n//2
    a=labels(n,sidon)
    degree=h*(k-1)*(a[-1]+a[-2])
    primes=1+h*(n*n*k).bit_length()
    for p in taking(_primes(max(degree,h)+3),primes):
        for point in range(2,degree+3):
            for shift in range(h+1):
                yield p,point,shift


def taking(it,k):
    for _ in range(k):yield next(it)


def bipartite_spectrum(n,edges,k,*,p=1000003,point=2,shift=1,sidon=False):
    """Field residues for all targets. A zero need not exclude a matching."""
    side,balanced=shores(n,edges)
    if not balanced:
        return [0]*(n//2+1)
    pos=[]
    size=[0,0]
    for c in side:
        pos.append(size[c])
        size[c]+=1
    w=weights(n,edges,k,p=p,point=point,shift=shift,sidon=sidon)
    positions=[]
    for (u,v,c),x in zip(edges,w):
        if side[u]:u,v=v,u
        positions.append((pos[u],pos[v],c,x))
    d=min(len({e[j] for e in positions if e[2]}) for j in (0,1))
    if p<=d:
        raise ValueError("need a larger prime for interpolation")
    values=[_det(n//2,positions,y,p) for y in range(d+1)]
    return interpolate(values,p)+[0]*(n//2-d)


def path_lift(n,edges):
    """Length-three substitution. Old vertices first, then private pairs."""
    new=[]
    for i,(u,v,c) in enumerate(edges):
        if v<u:u,v=v,u
        a=n+2*i
        new.extend([(u,a,c),(a,a+1,0),(v,a+1,0)])
    return n+2*len(edges),new


def push_labels(n,old_weights):
    """Encode arbitrary old multipliers by one label at every new vertex."""
    out=[1]*n
    for w in old_weights:out.extend((w-1,0))
    return out


def pair_table(edges,x):
    return [1+x[u]*x[v] for u,v,c in edges]
