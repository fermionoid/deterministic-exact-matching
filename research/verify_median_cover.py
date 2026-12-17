"""Cross-check the median rounding argument, including the circular boundary."""
from collections import Counter
from itertools import product
from random import Random
from fractions import Fraction
from median_cover import certificate, solve, round_girth, blocks
from verify_negative_cover import cycles, optimum


def _medians(cost, b):
    n = len(cost)
    data = list(enumerate(cost))
    result = Counter(inputs=1)
    groups, total = blocks(data,b)
    assert total==sum(cost)
    for j,(m,low,high) in enumerate(groups):
        end = (j+1)*b if j+1<len(groups) else n
        vals = [sum(cost[:i]) for i in range(j*b,end)]
        assert sorted(vals)[len(vals)//2]==m
        assert low | high == set(range(j*b,end))
        assert 2*min(len(low),len(high))>=b
    for D in range(0, min(3,b+1)):
        info = certificate(data,b,D)
        if -total>len(groups)*D:
            assert info is not None
        if info:
            src,dst,drop,wrap = info
            assert drop>D
            result['drops']+=1
            result['wraps']+=int(wrap)
            for i in dst:
                for j in src:
                    segment = [cost[(i+s)%n] for s in range((j-i)%n)]
                    assert 0<len(segment)<4*b and sum(segment)<=-drop
                    result['pairs']+=1
    return result


def all_words(n,b):
    stats = Counter()
    for word in product((-1,0,1),repeat=n):
        stats.update(_medians(list(word),b))
    return dict(stats)


def varied(seed,count):
    rng = Random(seed)
    stats = Counter()
    for i in range(count):
        b=rng.randrange(2,14)
        n=8*b+rng.randrange(3*b)
        stats.update(_medians([rng.choice((-1,-1,0,1)) for j in range(n)],b))
    return dict(stats)


def test_graph(n,arcs):
    sets = {C for C,g in cycles(n,arcs)}
    out=solve(n,arcs)
    opt=optimum(n,sets)
    assert all(not C.isdisjoint(out['vertices']) for C in sets)
    assert opt<=len(out['vertices'])<=out['cap']
    assert Fraction(out['mass'])<=3*opt
    return Counter(graphs=1,cyclic=int(bool(sets)),optimal=int(opt==len(out['vertices'])))


def small(start,count):
    stats = Counter()
    arcs=[(i,j) for i,j in product(range(3),repeat=2) if i!=j]
    for i in range(start,start+count):
        e = [(u,v,(i//(4**j))%4-2) for j,(u,v) in enumerate(arcs) if i//(4**j)%4]
        stats.update(test_graph(3,e))
    return dict(stats)


def randoms(seed,count):
    rng = Random(seed)
    stats=Counter()
    for i in range(count):
        n = 1+i%7
        es = [(u,v,rng.choice((-1,0,1))) for u,v in product(range(n),repeat=2) if rng.random()<.33]
        if es and i%2:es.append(rng.choice(es))
        stats.update(test_graph(n,es))
    return dict(stats)


def long_cycle(n,kind):
    # The only negative cycle uses every layer. For kind 2 every
    # transition is complete, so any surviving vertex per layer suffices.
    width=2 if kind==2 else 1
    w=[-1]*n if kind!=1 else [0]*(n-1)+[-1]
    if kind==3:
        # Force the first qualifying drop to cross the cyclic boundary.
        from math import isqrt
        b=n//8
        D=8*isqrt(b//2)
        assert n==8*b and b%2==0 and D<b
        w=[-1 if (i-(b//2-1))%b<D else 0 for i in range(n)]
        w[b//2-2]=-1
    arcs=[(width*i+j,width*((i+1)%n)+l,w[i]) for i,j,l in product(range(n),range(width),range(width))]
    trial = round_girth(n*width,arcs,n)
    cover = set(trial['vertices'])
    assert any(all(width*i+j in cover for j in range(width)) for i in range(n))
    assert len(cover)<=trial['cap']
    if kind==1:
        assert not trial['cuts'] and trial['dual']==1
    elif kind==3:
        assert certificate(list(enumerate(w)),b,trial['radius']*2)[3]
        assert trial['cuts'] and trial['charges'][0][3]==1
    else:
        assert trial['cuts'] and not trial['dual']
    trial.pop('vertices')
    return dict(n=n*width,kind=kind,**trial)


def run(kind,x=0,y=0):
    if kind=='words':return all_words(x,y)
    if kind=='varied':return varied(x,y)
    if kind=='all':return small(x,y)
    if kind=='random':return randoms(x,y)
    if kind=='long':return long_cycle(x,y)
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
