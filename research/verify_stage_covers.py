"""Reproduce the unequal board tests. HiGHS is needed only for the LP check.

The finite oracle enumerates one-lap negative cycles. They suffice for lower
bounds. It checks the claimed upper witnesses on the entire physical graph
including walks of several laps. See the companion paper for the uniform proof.
"""
from collections import Counter
from fractions import Fraction
from itertools import product,combinations
from random import Random

from stage_covers import family,formula,joint
from arc_cover import _potential
from median_cover import round_girth, solve as vertex_solve
from verify_arc_cover import exact,negative,one
from verify_negative_cover import cycles


def upper(width,boards,toll,vertex,n,arcs):
    """Exhaust all local marks and all subsets of stages for the upper bound."""
    options=[]
    b=width
    for i,M in enumerate(boards):
        if vertex:
            both=list(range(2*b))
            for k in range(len(both)+1):
                cover=next((set(G) for G in combinations(both,k)
                            if all(u in G or v+b in G for u,v in M)),None)
                if cover is not None:
                    options.append({3*b*i+v for v in cover})
                    break
        else:
            options.append({3*b*b*i+u*b+v for u,v in M})
    p=len(boards)-toll
    baseline=set(range(b if vertex else b*b))
    candidates=[(baseline,1)]
    for size in range(p,len(boards)+1):
        for inds in combinations(range(len(boards)),size):
            candidates.append((set.union(*(options[i] for i in inds)),size-p+1))
    I=min((S for S,d in candidates if d==1),key=len)
    F,d=min(candidates,key=lambda t: Fraction(len(t[0]),t[1]))
    deleted={e for e,(u,v,c) in enumerate(arcs) if (u in I or v in I)} if vertex else I
    assert _potential(n,arcs,[c for u,v,c in arcs],deleted) is not None
    # A negative closed walk of at most n steps using fewer than d marks
    # would contain a negative simple cycle violating this candidate.
    data=[(u,v,c,int((u if vertex else e) in F)) for e,(u,v,c) in enumerate(arcs)]
    for start in range(n):
        best={(start,0):0}
        for _ in range(n):
            nxt={}
            for u,v,c,w in data:
                for j in range(d-w):
                    if (u,j) in best:
                        nxt[v,j+w]=min(nxt.get((v,j+w),n+1),best[u,j]+c)
            assert all(k!=start or val>=0 for (k,z),val in nxt.items())
            if not nxt:break
            best=nxt
    return len(I),Fraction(len(F),d)


def lower(width,boards,toll,n,arcs):
    """Compute exact one-lap integral and fractional lower certificates."""
    import highspy as h
    b=width
    ids={(u,v):e for e,(u,v,c) in enumerate(arcs)}
    assert len(ids)==len(arcs)
    laps=[]
    for pos in product(range(b),repeat=3*len(boards)):
        vs=tuple(b*i+j for i,j in enumerate(pos))
        arc=tuple(ids[u,v] for u,v in zip(vs,vs[1:]+vs[:1]))
        if sum(arcs[e][2] for e in arc)<0:
            laps.append((arc,vs))
    stats=Counter(laps=len(laps))
    for vertex,m in enumerate((len(arcs),n)):
        sets=[p[vertex] for p in laps]
        tau,k=formula(b,boards,toll,vertex=bool(vertex))
        assert (tau,k)==upper(b,boards,toll,vertex,n,arcs)
        if not sets:
            assert k==0
            continue
        prob=h.Highs()
        prob.setOptionValue('output_flag',False)
        prob.setOptionValue('threads',1)
        x=[prob.addVariable(lb=0,obj=1.0) for _ in range(m)]
        for C in sets:
            prob.addConstr(prob.qsum(x[j] for j in C)>=1)
        prob.run()
        assert prob.getModelStatus()==h.HighsModelStatus.kOptimal
        # Only use the numerical solver to propose a packing. Check that
        # packing in rational arithmetic against every resource constraint.
        load=[Fraction(0) for _ in range(m)]
        prices=[Fraction(float(v)).limit_denominator(100000) for v in prob.getSolution().row_dual]
        assert len(prices)==len(sets) and min(prices)>=0 and sum(prices)==k
        for C,y in zip(sets,prices):
            if y:
                for j in C:load[j]+=y
        assert max(load)<=1
        # When ceiling of the exact packing value equals the displayed
        # integral cover size, the integer optimum already follows.
        ip=(k.numerator+k.denominator-1)//k.denominator
        if ip<tau:
            assert b<=2 and tau<=4
            ip=exact(sets,m)
            stats['subset_checks']+=1
        assert ip==tau
        stats['checked_packings']+=1
        stats['arc_ip' if not vertex else 'vertex_ip']+=ip
        stats['proper_gap']+=int(k<tau)
    stats['boards']=1
    return stats


def mixed(seed,count):
    import highspy
    rng=Random(seed)
    stats=Counter()
    for i in range(count):
        width=3 if i%5==0 else 2
        k=(1+i%2 if width==3 else 1+i%4)
        toll=rng.randrange(k)
        cells=list(product(range(width),repeat=2))
        board=[set(rng.sample(cells,rng.randrange(len(cells)+1))) for _ in range(k)]
        n,es=family(width,board,toll)
        stats.update(lower(width,board,toll,n,es))
    return dict(stats,highs=highspy.Highs().version())


def focused(seed,count):
    """Nontrivial LP optima, asymmetric markings, and integer lower bounds."""
    rng=Random(seed)
    stats=Counter()
    cells=list(product(range(2),repeat=2))
    for i in range(count):
        pattern=[(2,2,2,2),(1,1,1,1),(1,2,2,2),(1,1,1,2),(2,2,2,3)][i%5]
        board=[set(rng.sample(cells,t)) for t in pattern]
        n,es=family(2,board,2)
        stats.update(lower(2,board,2,n,es))
    return dict(stats)


def pair(k):
    n,arcs=joint(k)
    assert n==12*k**6-k*k and len(arcs)==6*(k**9+k**8)
    assert len(set((u,v) for u,v,_ in arcs))==len(arcs)
    a=k**3
    # All buffer vertices of the first stage of the larger-width ring.
    cut=set(range(2*a,3*a))
    rem={i for i,(u,v,w) in enumerate(arcs) if u in cut or v in cut}
    assert _potential(n,arcs,[w for u,v,w in arcs],rem) is not None
    marked=[i for i,(u,v,c) in enumerate(arcs) if c<0]
    deleted=set(marked[:k**3]+marked[2*k**3:2*k**3+k**4])
    assert len(deleted)==k**3+k**4
    assert _potential(n,arcs,[w for u,v,w in arcs],deleted) is not None
    return dict(n=n,m=len(arcs),vertex=len(cut),arc=len(deleted))


def adaptive(n,width):
    # A cycle with complete bipartite transitions between layers.
    es=[(width*i+j,width*((i+1)%n)+l,-1)
        for i,j,l in product(range(n),range(width),range(width))]
    result=round_girth(n*width,es,n,adaptive=True)
    assert any(all(width*i+j in result['vertices'] for j in range(width)) for i in range(n))
    result.pop('vertices')
    return result


def compare(seed,count):
    rng=Random(seed)
    stats=Counter()
    for i in range(count):
        n=1+i%6
        es=[(u,v,rng.choice((-10**30,-1,0,1))) for u,v in product(range(n),repeat=2)
            if rng.random()<.32]
        family=list(cycles(n,es))
        for option in (False,True):
            out=vertex_solve(n,es,adaptive=option)
            assert all(C.intersection(out['vertices']) for C,g in family)
            assert len(out['vertices'])<=out['cap']
        stats['graphs']+=1
        stats['negatives']+=len(family)
    return dict(stats)


def failure(seed,count):
    from arc_cover import solve as arc_solve
    rng=Random(seed)
    for i in range(count):
        n = 1+i%6
        a = [(u,v,rng.choice([-1,0,1])) for u,v in product(range(n),repeat=2)
             if rng.random()<.30]
        if a and i%3==1:
            u,v,c = rng.choice(a)
            a.extend([(u,v,c),(u,v,-10**25)])
        result=one(n,a,rng)
        if not result['pruned_opt']:
            v=arc_solve(n,a)
            best=exact(list(negative(n,a)),len(a))
            assert best<len(v['deleted'])
            return dict(index=i,n=n,arcs=a,minimum=best,returned=v['deleted'])
    return dict(missed=0)


def run(kind,x=0,y=0):
    if kind=='boards':return mixed(x,y)
    if kind=='focus':return focused(x,y)
    if kind=='join':return pair(x)
    if kind=='adaptive':return adaptive(x,y)
    if kind=='compare':return compare(x,y)
    if kind=='failure':return failure(x,y)
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
