"""Both integer and fractional cover optima on a cyclic sequence of boards.

A board is a set of marked pairs in range(width) x range(width). A lap pays
one unit at each of the first toll stages and gains one per marked pair used.
All four optima are exact rational numbers. No negative-cycle LP is solved.
"""
from fractions import Fraction
from itertools import accumulate, product
from span_flow import matching


def family(width, boards, toll):
    if not (isinstance(width,int) and width>0 and boards and 0<=toll<len(boards)):
        raise ValueError("check width, number of stages and toll")
    arcs=[]
    n=3*len(boards)*width
    for i,marked in enumerate(boards):
        if any(not (0<=u<width and 0<=v<width) for u,v in marked):
            raise ValueError('bad marked position')
        for offset in range(3):
            start=(3*i+offset)*width
            for u,v in product(range(width),repeat=2):
                cost=-int((u,v) in marked) if offset==0 else int(offset==1 and i<toll)
                arcs.append((start+u,(start+width+v)%n,cost))
    return n,arcs


def rank(width,marked):
    """Maximum cardinality of a matching of marked positions."""
    adj={u:[] for u in range(width)}
    for u,v in marked:
        adj[u].append(v)
    return len(matching(range(width),adj)[0])


def formula(width, boards, toll, *, vertex):
    """Compute (integer optimum, fractional optimum) by prefix sums."""
    costs=[rank(width,M) if vertex else len(M) for M in boards]
    sums=list(accumulate(sorted(costs)))
    p=len(boards)-toll
    capacity=width if vertex else width**2
    if not (1<=p<=len(boards)):
        raise ValueError("invalid toll")
    integral=min(capacity,sums[p-1])
    relaxed=min([Fraction(capacity)]+[Fraction(sums[j-1],j-p+1) for j in range(p,len(boards)+1)])
    return integral,relaxed


def limits(width, boards, toll):
    """Return the four claimed optima as exact numbers suitable for JSON."""
    boards=[set(M) for M in boards]
    result={}
    for flag in (False,True):
        tau,kappa=formula(width,boards,toll,vertex=flag)
        result['vertex' if flag else 'arc']=dict(integral=tau,fractional=str(kappa))
    return result


def joint(k):
    """Two rings sharing buffer vertices. Both ratios grow on one graph."""
    if not isinstance(k,int) or k<2:
        raise ValueError('k >= 2 required')
    a,b=k**3,k**4
    n0,E=family(a,[{(0,0)}]*(2*a),a)
    w=k*k
    n1,F=family(w,[{(0,0)}]*(2*b),b)
    def relabel(v):
        if 2*w<=v<3*w:
            return 2*a+(v-2*w)
        return n0+v-(w if v>=3*w else 0)
    return n0+n1-w,E+[(relabel(u),relabel(v),c) for u,v,c in F]


if __name__=='__main__':
    import sys,json
    req=json.load(sys.stdin)
    print(json.dumps(limits(req['width'],[set(map(tuple,A)) for A in req['boards']],req['toll'])))
