"""Odd cluster substitution for the first nonzero coefficient of Exact Matching.

Port and guard indices in the proof start at 1, here at 0. See response-lift.md.
Loops are not allowed. For parallel inputs preserve the physical edge IDs.
"""
from palette import _input


def lift(n, edges, k=6):
    """Keep the exact red target. Return (new_order, new_edges, external_offset).

    The k*k copies of physical edge i occupy the interval starting at
    external_offset + k*k*i. In every perfect matching exactly one external
    edge is incident to each vertex cluster.
    """
    if not isinstance(k,int) or k<4 or k%2:
        raise ValueError('k must be even and at least four')
    original = _input(n,edges)
    size = 2*k-1
    new = []
    for u in range(n):
        a=size*u
        for i in range(k-1):
            for j in range(k):
                if j not in (i,i+1):
                    new.append((a+j,a+k+i,0))
    start = len(new)
    for x,y,c in original:
        for i in range(k):
            for j in range(k):
                new.append((size*x+i,size*y+j,c))
    return size*n,new,start


def contract(ids,n,edges,k,target):
    """Verify the matching and recover its physical original edges."""
    nn,es,offset = lift(n,edges,k)
    ids = list(ids)
    if any(not isinstance(e,int) or e<0 or e>=len(es) for e in ids):
        raise ValueError('unknown edge')
    if sorted(x for e in ids for x in es[e][:2])!=list(range(nn)) or sum(es[e][2] for e in ids)!=target:
        raise ValueError('not a target matching of the lift')
    old = sorted((i-offset)//(k*k) for i in ids if i>=offset)
    if sorted(x for e in old for x in edges[e][:2])!=list(range(n)) or sum(edges[e][2] for e in old)!=target:
        raise ArithmeticError('contraction failed')
    return old


def extend(ids,n,edges,k,target):
    """Use port zero as the exposed port in every cluster.
    Guard i takes a cyclic shift of the remaining ports, avoiding i and i+1.
    """
    _,_,offset = lift(n,edges,k)
    ids=list(ids)
    if any(not isinstance(e,int) or e<0 or e>=len(edges) for e in ids):
        raise ValueError('unknown original edge')
    if sorted(x for e in ids for x in edges[e][:2])!=list(range(n)) or sum(edges[e][2] for e in ids)!=target:
        raise ValueError('not a target matching of the input')
    chosen=[offset+k*k*e for e in ids]
    for v in range(n):
        for i in range(k-1):
            j=(i+1)%(k-1)+1
            slot=j if j<i else j-2
            chosen.append((v*(k-1)+i)*(k-2)+slot)
    if contract(chosen,n,edges,k,target)!=sorted(ids):
        raise ArithmeticError('failed inverse')
    return sorted(chosen)


def linear_forms(values, m, k):
    """Given just the values on external edge copies, compute the leading variables."""
    if len(values)!=m*k*k:
        raise ValueError('expect exactly k^2 entries per edge')
    return [sum((-1)**(i+j)*values[(e*k+i)*k+j]
                for i in range(k) for j in range(k)) for e in range(m)]
