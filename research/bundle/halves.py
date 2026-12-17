"""An equal split with one ordinary perfect matching in the retained graph.

See halves.md. Construct the graph with build(n,edges,t). The two witness
maps are plant(n,edges,r,matching,t) and project(n,edges,r,ids,t).
peel() takes only the output graph and the candidate split. It certifies
the planted cases and returns None if leaf removal stalls or fails.
"""
from collections import deque
from itertools import product
from palette import _input
from rank_table import path_lift


def _verify(n,es,r,ids):
    ids=list(ids)
    if (any(not isinstance(e,int) or not 0<=e<len(es) for e in ids) or
        sorted(v for e in ids for v in es[e][:2])!=list(range(n)) or
        sum(es[e][2] for e in ids)!=r):
        raise ValueError('invalid exact perfect matching')
    return sorted(ids)


def normalize(n,edges):
    """Triple the slots, then give exactly 3(m-h) of them two extra vertices."""
    es=_input(n,edges)
    if n<2 or n%2 or len(es)<n//2:
        raise ValueError('handle the empty, odd or edge-deficient case separately')
    slots=es*3
    long=3*(len(es)-n//2)
    order,paths=path_lift(n,slots[:long])
    result=paths+slots[long:]
    assert len(result)==3*(order//2)
    return order,result,long


def dense(n,edges,t):
    """In cluster v, indices are A ports, B ports, A guards 1..t-1, B guards."""
    if not isinstance(t,int) or t<4:
        raise ValueError('the dense construction requires t >= 4')
    stride=4*t-1
    es=_input(n,edges)
    out=[]
    for v in range(n):
        a=v*stride
        for i in range(1,2*t):
            guard=a+2*t+i-1
            side,j=divmod(i,t)
            out.append((a+i,guard,0))
            out.extend((a+(1-side)*t+k,guard,0) for k in range(t) if k!=j)
    offset=len(out)
    for u,v,c in es:
        out.extend((u*stride+i,v*stride+j,c) for i,j in product(range(2*t),repeat=2))
    return stride*n,out,offset


def build(n,edges,t=0):
    """The construction never receives the target or a solution."""
    nn,ee,_=normalize(n,edges)
    board=path_lift(nn,ee)
    return dense(*board,t)[:2] if t else board


def expand_bits(bits,t):
    if not isinstance(t,int) or t<4:
        raise ValueError('the dense construction requires t >= 4')
    out=[]
    for b in bits:
        out.extend([b]*t+[1-b]*t+[b]*(t-1)+[1-b]*t)
    return out


def plant(n,edges,r,matching,t=0):
    """Map an old matching to a balanced split using one copy of each slot."""
    es=_input(n,edges)
    chosen=set(_verify(n,es,r,matching))
    nn,ee,long=normalize(n,es)
    expanded=[]
    for i in range(3*len(es)):
        b=int(i in chosen)
        expanded.extend([b,1-b,b] if i<long else [b])
    _verify(nn,ee,r,[i for i,b in enumerate(expanded) if b])
    bits=[0]*nn+[1-b for b in expanded for _ in range(2)]
    assert 2*sum(bits)==len(bits)
    return expand_bits(bits,t) if t else bits


def project(n,edges,r,ids,t=0):
    """Project any physical target matching, including noncanonical ones."""
    es=_input(n,edges)
    nn,ee,long=normalize(n,es)
    order,board=path_lift(nn,ee)
    if t:
        total,large,start=dense(order,board,t)
        chosen=_verify(total,large,r,ids)
        ids=[(e-start)//(4*t*t) for e in chosen if e>=start]
    chosen=_verify(order,board,r,ids)
    middle=_verify(nn,ee,r,[e//3 for e in chosen if e%3==0])
    slots=[e//3 if e<3*long else e-2*long
           for e in middle if e>=3*long or e%3==0]
    return _verify(n,es,r,[e%len(es) for e in slots])


def peel(n,edges,bits,r):
    """A successful run proves uniqueness without any layout information."""
    if len(bits)!=n or 2*sum(bits)!=n or any(b not in (0,1) for b in bits):
        raise ValueError('expected an equal split')
    es=_input(n,edges)
    incident=[set() for _ in range(n)]
    for e,(u,v,c) in enumerate(es):
        if bits[u]==bits[v]:
            incident[u].add(e)
            incident[v].add(e)
    queue=deque(v for v in range(n) if len(incident[v])==1)
    ids=[]
    while queue:
        u=queue.popleft()
        if not incident[u]:
            continue
        e,=incident[u]
        ids.append(e)
        x,y,_=es[e]
        for f in incident[x]|incident[y]:
            a,b,_=es[f]
            incident[a].discard(f)
            incident[b].discard(f)
            for v in (a,b):
                if len(incident[v])==1:
                    queue.append(v)
    if 2*len(ids)!=n or sum(es[e][2] for e in ids)!=r:
        return None
    return _verify(n,es,r,ids)
