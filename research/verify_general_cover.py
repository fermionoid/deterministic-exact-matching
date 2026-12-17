"""Finite checks for general_cover.py. No equality with an unknown LP optimum is assumed."""
from collections import Counter
from itertools import combinations
from random import Random

from general_cover import (Engine, ScaleError, Short, _check_cover, _expand,
                           _oracle, cost, solve, vertices, prune)


def matchings(E,V):
    if not V:
        yield set()
        return
    first=min(V)
    for i,(u,v,c) in enumerate(E):
        if first in (u,v) and u in V and v in V:
            for other in matchings(E,V-{u,v}):
                yield other|{i}


def audit(E,M,rng):
    V=vertices(E,M)
    ref=cost(E,M)
    full=list(matchings(E,V))
    cheaper=[F for F in full if cost(E,F)<ref]
    result=solve(E,M)
    assert set(result['pins'])<=M and len(result['pins'])<=result['cap']
    assert all(not set(result['pins'])<=F for F in cheaper)
    for i in result['pins']:
        assert any(set(result['pins'])-{i}<=F for F in cheaper)
    answer=Counter(inputs=1,improvable=int(bool(cheaper)),cheaper=len(cheaper))
    for k in range(1+len(M)):
        if any(not any(set(ids)<=F for F in cheaper) for ids in combinations(M,k)):
            answer['tight']+=int(k==len(result['pins']))
            break
    z=[rng.randint(1,10) for _ in M]
    big,own=_expand(E,M,z)
    after=list(matchings(big,vertices(big,own)))
    assert Counter(cost(big,F) for F in after)==Counter(cost(E,F) for F in full)
    answer['matching_terms']+=len(full)
    for q in (2,2*len(M)+1):
        ok,ids=_oracle(E,M,z,q,1,1,5,Counter())
        if ok:
            assert all(not ids<=F for F in cheaper)
            answer['covers']+=1
        else:
            answer['light']+=1
            assert len(M)*sum(w for e,w in zip(sorted(M),z) if e in ids)<q*sum(z)
            assert any(M-F==ids for F in cheaper)
    return answer


def small(index,count):
    rng=Random(index+8704)
    stats=Counter()
    for i in range(index,index+count):
        pairs=list(combinations(range(4),2))
        E=[(u,v,(i//(3**j))%3-1) for j,(u,v) in enumerate(pairs) if (i//(3**j))%3]
        for M in matchings(E,set(range(4))):
            stats.update(audit(E,M,rng))
    return dict(stats)


def randoms(seed,count):
    stats=Counter()
    rng=Random(seed)
    for i in range(count):
        n=2+i%4
        E=[(2*j,2*j+1,rng.randrange(2)) for j in range(n)]
        E.extend((u,v,rng.randrange(2)) for u,v in combinations(range(2*n),2)
                 if (v//2!=u//2 and rng.random()<.4))
        if i%3==0:
            u,v,b=E[0]
            E.append((v,u,1-b))
        stats.update(audit(E,set(range(n)),rng))
    return dict(stats)


def regions(seed,count):
    """Size-three odd parts and a barrier. Compare each local result with enumeration."""
    stats=Counter()
    rng=Random(seed)
    for i in range(count):
        n=2+i%3
        parts=[set(range(n+3*j,n+3*j+3)) for j in range(n)]
        X=set(range(n))
        E=[]
        for j in X:
            u,v,w=sorted(parts[j])
            E.extend([(j,u,rng.randrange(2)),(v,w,rng.randrange(2))])
        M=set(range(len(E)))
        for C in parts:
            E.extend((u,v,rng.randrange(2)) for u,v in combinations(C,2))
        E.extend((u,v,rng.randrange(2)) for u in X for v in range(n,4*n) if rng.random()<.26)
        for q in (3,2*n+1):
            stats['queries']+=1
            engine=Engine(E,q,3,1,6,stats)
            try:
                pins=engine.process_parts(M,X,set(),parts)
            except Short as e:
                assert len(e.old)<q and cost(E,e.new)<cost(E,e.old)
                assert vertices(E,e.new)==vertices(E,e.old) and set(e.old)<=M
                stats['light']+=1
            else:
                _check_cover(E,M,pins)
                stats['cover']+=1
                if n<=3:
                    assert all(not pins<=F or cost(E,F)>=cost(E,M)
                               for F in matchings(E,vertices(E,M)))
        if n<=3:
            stats['enumerated']+=1
    return dict(stats)


def window(n,kind):
    """The all-blue off-diagonal cycle has no shorter all-blue alternative."""
    E=[(2*i,2*i+1,1) for i in range(n)]
    E.extend((2*i+1,(2*i+2)%(2*n),0) for i in range(n))
    if kind:
        E.extend((i,j,1) for i,j in combinations(range(2*n),2)
                 if j-i>1 and (i,j)!=(0,2*n-1))
    M=set(range(n))
    stats=Counter()
    a=4
    q=n//2
    R=1
    # Small radii test the branches, not the asymptotic numerical cap.
    engine=Engine(E,q,a,R,(8*n-1).bit_length(),stats)
    try:
        pins=engine.run(M)
    except Short as e:
        assert len(e.old)<q and cost(E,e.new)<cost(E,e.old)
        assert vertices(E,e.old)==vertices(E,e.new)
        return dict(stats,result='light',length=len(e.old))
    except ScaleError:
        stats['scale_misses']+=1
        pins=set(solve(E,M,trials=0)['pins'])
    _check_cover(E,M,pins)
    return dict(stats,result='cover',pins=len(pins),after_prune=len(prune(E,M,pins)))


def wrapped(n):
    """An adaptive call on a single isolated improvement inside a long reference."""
    E=[(2*i,2*i+1,1) for i in range(n)]+[(0,2,0),(1,3,0)]
    M=set(range(n))
    out=solve(E,M)
    _check_cover(E,M,set(out['pins']))
    assert len(out['pins'])==1 and out['trace']['light']>=1
    return out


def run(kind,x=0,y=0):
    if kind=='small':return small(x,y)
    if kind=='random':return randoms(x,y)
    if kind=='region':return regions(x,y)
    if kind=='window':return window(x,y)
    if kind=='wrap':return wrapped(x)
    raise ValueError(kind)


if __name__=='__main__':
    import sys,json
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
