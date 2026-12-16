"""Push one scalar test through a two-colour Serial instance, or pull back two.

The public API uses integer tables. Pullbacks may have rational entries.
This code works with the stored slot IDs and does not need a target witness.
"""
from fractions import Fraction
from math import prod


def _ends(network,i):
    u,v,_=network.edges[i]
    return u,v


def _parity(pairs):
    seq=[v for pair in pairs for v in pair]
    order={v:i for i,v in enumerate(sorted(seq))}
    if len(order)!=len(seq):
        raise ArithmeticError('repeated endpoint')
    seen=set()
    result=1
    for i in range(len(seq)):
        if i in seen:
            continue
        j=i
        while j not in seen:
            seen.add(j)
            j=order[seq[j]]
            if j!=i:
                result=-result
    return result


def _orientation(network,wire):
    """Compare the two reference completions on identical ordered vertices."""
    links,gates=wire
    used=[_ends(network,i) for g in gates for i in g[1][0]]
    off=[_ends(network,i) for i in links]+[_ends(network,i) for g in gates for i in g[0][0]]
    terminals=sorted({v for p in used for v in p}-{v for p in off for v in p})
    if len(terminals)!=2:
        raise ArithmeticError('terminal set')
    return _parity(used)*_parity(off+[tuple(terminals)])


def push(network,table):
    """Return the non-unit entries of one test, without seeing any solution.

    All active A wires have q switches. Their common sign is fixed using
    the anchor as a reference. All of B stays at the unit centre.
    """
    m=len(network.base.original_es)
    if len(table)!=m or not all(isinstance(x,int) for x in table):
        raise ValueError('expected one integer per physical edge')
    anchor=_orientation(network,network.wires[0,m])
    edits={}
    for i,a in enumerate(list(table)+[1]):
        wire=network.wires[0,i]
        eps=anchor*_orientation(network,wire)
        for k,g in enumerate(wire[1]):
            value=1+(eps*a if k==0 else 1)
            if value!=1:
                edits[g[1][0][2]]=value
    return edits


def binary(network,table):
    """Realize signed powers of two (or zero) using only entries 1 and 2.

    The two active-only square edges give opposite unit changes. Doubling
    a meter supplies one additional power of two only in the active state.
    """
    m=len(network.base.original_es)
    if len(table)!=m or not all(isinstance(x,int) for x in table):
        raise ValueError('expected one integer per physical edge')
    anchor=_orientation(network,network.wires[0,m])
    edits={}
    for i,value in enumerate(list(table)+[1]):
        if value==0:
            continue
        d=abs(value).bit_length()-1
        if (1<<d)!=abs(value) or d>network.q:
            raise ValueError('use zero or a signed power of two through 2^q')
        wire=network.wires[0,i]
        negative=anchor*_orientation(network,wire)*value<0
        for k,g in enumerate(wire[1]):
            edits[g[1][int(k==0 and negative)][2]]=2
            if k<d:
                edits[g[1][0][0]]=2
    return edits


def amplitudes(network,wire,weights):
    """Inactive and active amplitudes relative to the inactive reference."""
    links,gates=wire
    def mul(ids):
        return prod(weights.get(i,1) for i in ids)
    idle=mul(links)
    used=_orientation(network,wire)
    for off,on in gates:
        idle*=mul(off[0])+mul(off[1])
        used*=mul(on[0])-mul(on[1])
    return idle,used


def pull(network,weights):
    """Return two tests, one per copy. A nonzero target on the lift implies
    a nonzero old target in at least one test. No division by zero."""
    out=[]
    es=network.base.original_es
    for copy in (0,1):
        data=[amplitudes(network,network.wires[copy,i],weights) for i in range(len(es))]
        forced={e for e,(a,b) in enumerate(data) if not a}
        ends=[x for e in forced for x in es[e][:2]]
        if len(set(ends))!=2*len(forced):
            out.append([Fraction(0)]*len(es))
            continue
        occupied=set(ends)
        table=[]
        for i,(a,b) in enumerate(data):
            u,v,c=es[i]
            if i in forced:
                table.append(Fraction(b))
            elif u in occupied or v in occupied:
                table.append(Fraction(0))
            else:
                table.append(Fraction(b,a))
        out.append(table)
    return out
