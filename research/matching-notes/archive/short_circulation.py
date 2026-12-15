"""Constructive short decompositions and balanced disjoint packs, exact rational arithmetic."""
from fractions import Fraction as F
from collections import defaultdict
from math import ceil
from local_interval import split_arcs


def close_bridges(n, arcs, flow, L, delta=F(1,2)):
    """arcs: (u,v,gain). flow is a positive rational circulation on active sites.

    Decompose using the exact Markov-bridge proof, without sampling. Expects the
    chosen L, delta to satisfy the entrywise hypothesis. No LP solver required.
    """
    k = ceil(F(2,1)/delta)
    assert k>=2 and L>0 and 0<delta<=1 and len(arcs)==len(flow)
    f = list(map(F,flow))
    out,inc = [F(0)]*n,[F(0)]*n
    for (i,j,_),z in zip(arcs,f):
        assert z>0
        out[i] += z
        inc[j] += z
    assert out==inc and min(out)>0
    W = sum(f)
    pi = [z/W for z in out]
    p = [z/out[i] for z,(i,j,g) in zip(f,arcs)]
    # P^h on sites, keeping physical arc probabilities for the final lift.
    power = [[[F(i==j) for j in range(n)] for i in range(n)]]
    for h in range(L):
        table = [[F(0)]*n for _ in range(n)]
        for u in range(n):
            for e,(i,j,_) in enumerate(arcs):
                table[u][j] += power[-1][u][i]*p[e]
        power.append(table)
    M=power[L]
    assert all(M[i][j]>=delta*pi[j] for i in range(n) for j in range(n))
    J = [pi]*n
    if k>=3:
        Q = [[(k*M[i][j]-2*pi[j])/(k-2) for j in range(n)] for i in range(n)]
    # The two resets are at the first and last macro steps. No rotation is
    # needed for the sum of arc counts. The root is the last reset's output.
    weights = defaultdict(F)
    for root in range(n):
        layers = []
        for stage in range(k):
            if stage == 0:
                joint = [(root,j,pi[j]) for j in range(n)]
            elif stage==k-1:
                joint = [(i,root,pi[i]) for i in range(n)]
            else:
                joint = [(i,j,pi[i]*Q[i][j]) for i in range(n)
                         for j in range(n) if Q[i][j]]
            for step in range(L):
                edges = [dict() for i in range(n)]
                terms = [(a,b,z/M[a][b]) for a,b,z in joint]
                for e,(i,j,_) in enumerate(arcs):
                    value = p[e]*sum(z*power[step][a][i]*power[L-step-1][j][b]
                                     for a,b,z in terms)
                    if value:
                        edges[i][e]=value
                layers.append(edges)
        total = F(0)
        while layers[0][root]:
            u = root
            path = []
            mass = F(1)
            for edges in layers:
                e = next(iter(edges[u]))
                mass = min(mass,edges[u][e])
                path.append(e)
                u = arcs[e][1]
            assert u==root and mass>0
            total+=mass
            for edges,e in zip(layers,path):
                row = edges[arcs[e][0]]
                row[e]-=mass
                if not row[e]:
                    del row[e]
            for move in split_arcs(path, arcs):
                weights[move] += mass*pi[root]*W/(k*L)
        assert total==1
    recover=[F(0)]*len(f)
    for move,z in weights.items():
        assert len(move.sites)<=k*L and z>0 and len(move.sites)==len(set(move.sites))
        for e in move.edges:recover[e]+=z
    assert recover==f
    return dict(weights)


def balanced(moves, coeff, s, secondary=None, B=1):
    """Return indices of a disjoint, zero-gain subfamily, if guaranteed.

    With secondary gains supplied, require their returned sum to be nonpositive.
    At or below the sufficient threshold, failure is inconclusive.
    """
    m=len(moves)
    coeff = list(map(F,coeff))
    assert len(coeff)==m and all(x>=0 for x in coeff) and s>=1
    use = defaultdict(F)
    for c,z in zip(moves,coeff):
        assert 1<=len(c.sites)<=s and abs(c.gain)<=s
        assert len(set(c.sites))==len(c.sites)
        for i in c.sites:use[i]+=z
    assert max(use.values(),default=0)<=1
    W=sum(use.values())
    assert sum(c.gain*z for c,z in zip(moves,coeff))==0
    if secondary is None:
        h=[0]*m
    else:
        h=list(secondary)
        assert B>=1 and len(h)==m
        assert all(abs(x)<=s*B and x==int(x) for x in h)
        assert sum(x*z for x,z in zip(h,coeff))<=0
    pos,neg=[],[]
    for i,c in enumerate(moves):
        if coeff[i]<=0:continue
        if not c.gain:
            if h[i]<=0:return [i]
        elif c.gain>0:pos.append(i)
        else:neg.append(i)
    if secondary is not None:
        eps=F(1,3*s)
        def ratio(i):return (h[i]-eps)/moves[i].gain
        thresh=2*s*s if s>=2 else 1
        running=F(0)
        alpha=s*B+eps
        for i in sorted(pos,key=ratio):
            running+=coeff[i]
            if running>thresh:
                alpha=ratio(i)
                break
        pos=[i for i in pos if ratio(i)<=alpha]
        neg=[i for i in neg if ratio(i)>=alpha]
    forbidden=set()
    chain=[]
    prefix={0:0}
    total=0
    for j in range(1,2*s+1):
        choose = pos if total<=0 else neg
        i=next((i for i in choose if forbidden.isdisjoint(moves[i].sites)),None)
        if i is None:
            assert W<=(4*s**4 if secondary is None else 24*B*s**6)
            return None
        total+=moves[i].gain
        forbidden.update(moves[i].sites)
        chain.append(i)
        if total in prefix:
            result=chain[prefix[total]:]
            assert result and sum(moves[u].gain for u in result)==0
            assert sum(h[u] for u in result)<=0
            return result
        prefix[total]=j
    raise AssertionError("a prefix sum must repeat")
