"""Balanced induced-subgraph tests for Exact Matching. See partitions.md.

Vertices use indices 0,...,n-1. A split is a list of n zero/one entries.
All coefficient tests keep a single common red variable on both sides.
"""
from itertools import product
from palette import _input
from rank_table import path_lift


def twin_lift(n, edges, t=2):
    """Replace each vertex by 2t ports and 2t-1 guards. Ports come first."""
    if n%2 or not isinstance(t,int) or t<1:
        raise ValueError('even order and positive integer parameter required')
    es=_input(n,edges)
    stride=4*t-1
    out=[]
    for v in range(n):
        a=stride*v
        for i,j in product(range(2*t),range(2*t-1)):
            if i//2!=j//2 or j==2*t-2:
                out.append((a+i,a+2*t+j,0))
    for u,v,c in es:
        out.extend((stride*u+i,stride*v+j,c)
                   for i,j in product(range(2*t),repeat=2))
    return n*stride,out


def lift_split(bits,t):
    """Lift a successful two-class split with the exact same signed value."""
    return [bit for s in bits for bit in [0,1]*(2*t-1)+[s]]


def forget_pairs(bits,t):
    if len(bits)%(4*t-1):
        raise ValueError('incomplete cluster')
    if any(bits[j]==bits[j+1] for i in range(0,len(bits),4*t-1)
           for j in range(i,i+4*t-2,2)):
        raise ValueError('an equal pair forces cancellation')
    return bits[4*t-2::4*t-1]


def right_twins(n,edges):
    """On a board, duplicate each column and add its single private row."""
    es=_input(n,edges)
    h=n//2
    if n%2 or any(not u<h<=v for u,v,c in es):
        raise ValueError('expected two equal shores in order')
    out=[(u,n+2*(v-h)+j,c) for u,v,c in es for j in (0,1)]
    out.extend((h+i,n+2*i+j,0) for i in range(h) for j in (0,1))
    return 2*n,out


def board_split(bits):
    """Old shore bits, complemented private rows, then split copies."""
    h=len(bits)//2
    return bits[:h]+[1-b for b in bits[h:]]+[0,1]*h


def path_board(n,edges):
    """The length-three substitution in shore order, permuting old columns."""
    h=n//2
    es=_input(n,edges)
    if n%2 or any(not u<h<=v for u,v,c in es):
        raise ValueError('expected two equal shores in order')
    n2,path=path_lift(n,es)
    order=list(range(h))+list(range(n+1,n2,2))+list(range(h,n))+list(range(n,n2,2))
    pos=[0]*n2
    for i,v in enumerate(order):
        pos[v]=i
    return n2,[(min(pos[x],pos[y]),max(pos[x],pos[y]),c) for x,y,c in path],order


def encode(n,edges,t=2):
    """Balanced certificate reduction on an arbitrary nonempty support.

    The target is unchanged. The triple copy makes the final graph simple
    after subdivision and leaves space for balancing an isolating split.
    """
    es=copy_slots(n,edges)
    n2,path=path_lift(n,es)
    return twin_lift(n2,path,t)


def mask_weights(edges,bits):
    return [int(bits[u]==bits[v]) for u,v,c in edges]


def target(n,edges,bits,r,p=1000003):
    """Residue of the signed induced product including its shuffle sign."""
    from response import _coeff
    if n%2 or len(bits)!=n or any(b not in (0,1) for b in bits) or p<=n//2:
        raise ValueError('check order, split and interpolation prime')
    es=_input(n,edges)
    return _coeff(list(range(n)),es,mask_weights(es,bits),r,p)


def copy_slots(n,edges):
    es=_input(n,edges)
    if n%2 or n<2 or not es or len(es)<n//2:
        raise ValueError('handle elementary size exclusions separately')
    more=es*3
    if (len(more)+n//2)%2:
        more.append(es[0])
    return more


def balance(n,edges,solution,r,t=2,p=1000003):
    """Convert a known matching into a balanced signed split of encode().

    The caller supplies a prime larger than the number of copied slots.
    The witness argument only uses this smaller field on the old graph.
    """
    from response import _coeff
    old=_input(n,edges)
    chosen=list(solution)
    if (any(e not in range(len(old)) for e in chosen) or
        sorted(i for e in chosen for i in old[e][:2])!=list(range(n)) or
        sum(old[e][2] for e in chosen)!=r):
        raise ValueError('supply a perfect matching of the requested count')
    es=copy_slots(n,old)
    m=len(es)
    if p<=m:
        raise ValueError('need a larger prime')
    h=n//2
    w=[1]*m
    # Remove the requirement to take one particular edge at a time.
    for i,e in enumerate(chosen):
        rest=chosen[i+1:]
        used={v for j in rest for v in es[j][:2]}
        live=[v for v in range(n) if v not in used]
        if not _coeff(live,es,w,r-sum(es[j][2] for j in rest),p):
            w[e]=0
    # Delete further slots without annihilating the current sum.
    need=(m+h)//2
    while w.count(0)<need:
        for i in range(m):
            if w[i]:
                w[i]=0
                if _coeff(list(range(n)),es,w,r,p):
                    break
                w[i]=1
        else:
            raise ArithmeticError('inconsistent extension')
    bits=[0]*n+[1-x for x in w for _ in (0,1)]
    assert sum(bits)*2==len(bits)
    return lift_split(bits,t)


def recover(n,edges,bits,r,t=2,p=1000003):
    """Extract an original matching from a split nonzero modulo prime p.

    The check and recovery are performed on the smaller path graph.
    """
    from response import _recover
    old=_input(n,edges)
    es=copy_slots(n,old)
    n2,path=path_lift(n,es)
    core=forget_pairs(bits,t)
    if not target(n2,path,core,r,p):
        raise ValueError('split inconclusive modulo this prime')
    paths=_recover(n2,path,mask_weights(path,core),r,p)
    chosen=sorted((i//3)%len(old) for i in paths if i%3==0)
    assert sorted(v for i in chosen for v in old[i][:2])==list(range(n))
    assert sum(old[i][2] for i in chosen)==r
    return chosen
