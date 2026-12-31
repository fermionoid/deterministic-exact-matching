"""Prescribed parity on optimal disjoint even cycles.
Vertices are consecutive around each cycle, ordered as listed. Each entry of cycles
lists boundary edge IDs starting at the lowest vertex of the block. No upper bound
on crossings is assumed by default. An optional cap requires the promise in the note.
"""
from collections import defaultdict
from itertools import combinations,product
from tree_cycle import minimum,derive,keep,join,witness

unit={0:(0,())}

def reduce_factors(factors,domains,stats):
    """Eliminate variables ordered by current neighborhood size."""
    live=set(domains)
    while live:
        near={e:{e} for e in live}
        for scope,d in factors:
            for e in scope:near[e].update(scope)
        x=min(live,key=lambda e:(len(near[e]),e))
        live.remove(x)
        touched=[(scope,d) for scope,d in factors if x in scope]
        factors=[(scope,d) for scope,d in factors if x not in scope]
        bag=(x,)+tuple(sorted(near[x]-{x}))
        stats['bag']=max(stats['bag'],len(bag))
        queries=[(tuple(bag.index(y) for y in S),D) for S,D in touched]
        R={}
        for values in product(*(domains[e] for e in bag)):
            stats['states']+=1
            U=unit
            for loc,D in queries:
                row=D.get(tuple(values[i] for i in loc))
                if not row:
                    U={}
                    break
                U=join({},U,row)
            if U:
                V=R.setdefault(values[1:],{})
                for p,(c,t) in U.items():keep(V,p,c,t)
        factors.append((bag[1:],R))
    result=unit
    for S,D in factors:
        assert not S
        result=join({},result,D.get((),{}))
    return {p:(w,witness(t)) for p,(w,t) in result.items()}

def solve(E,cycles,cap=None,verify=True,stats=None):
    if stats is None:stats={}
    stats.update(bag=0,states=0,tables=0)
    if not cycles or cap is not None and (not isinstance(cap,int) or cap<0):
        raise ValueError("bad input")
    block=[];starts=[];phases=unit
    for i,C in enumerate(cycles):
        n=len(C);off=len(block)
        if n<2 or n%2 or len(set(C))!=n:raise ValueError('invalid cycle')
        starts.append(off)
        block.extend([i]*n)
        for a,j in enumerate(C):
            if not 0<=j<len(E) or set(E[j][:2])!={off+a,off+(a+1)%n}:
                raise ValueError('boundary mismatch')
        P={}
        for h in range(2):
            ids=tuple(C[h::2])
            w=sum(E[j][2] for j in ids)
            if h==0:cost=w
            elif cost!=w:raise ValueError('inequal phase costs')
            keep(P,sum(E[j][3] for j in ids)%2,w,ids)
        phases=join({},phases,P)
    local=[[] for C in cycles];cross=defaultdict(list)
    for j,(a,b,w,p) in enumerate(E):
        if not(0<=a<len(block) and 0<=b<len(block) and a!=b and
               isinstance(w,int) and p in (0,1)):raise ValueError('bad edge')
        i,l=sorted((block[a],block[b]))
        if i==l:local[i].append(j)
        else:cross[i,l].append(j)
    if verify and minimum(len(block),E)!=next(iter(phases.values()))[0]:
        raise ValueError('baseline not globally optimal')
    if len(phases)==2:return {p:(w,witness(t)) for p,(w,t) in phases.items()}
    domains={};factors=[]
    def matchings(ids,rem,occupied=frozenset(),first=0,chosen=()):
        yield chosen
        if rem:
            for k in range(first,len(ids)):
                e=ids[k];ends=set(E[e][:2])
                if not occupied&ends:
                    yield from matchings(ids,rem-1,occupied|ends,k+1,chosen+(e,))
    for e,ids in cross.items():
        limit=min(len(cycles[i]) for i in e)
        if cap is not None:limit=min(cap,limit)
        domains[e]=list(matchings(ids,limit))
        factors.append(((e,),{(L,):{sum(E[j][3] for j in L)%2:
                       (sum(E[j][2] for j in L),L)} for L in domains[e]}))
    for i,C in enumerate(cycles):
        off=starts[i]
        S=tuple(e for e in domains if i in e);D={};cached={}
        for choice in product(*(domains[e] for e in S)):
            port=[v for L in choice for j in L for v in E[j][:2] if block[v]==i]
            P=frozenset(port)
            if len(port)!=len(P) or len(P)%2:continue
            if P not in cached:
                stats['tables']+=1
                ids=[j for j in local[i] if P.isdisjoint(E[j][:2])]
                edges=[(E[j][0]-off,E[j][1]-off,*E[j][2:]) for j in ids]
                edges.extend((a-off,b-off,0,0) for a,b in combinations(sorted(P),2))
                table=derive(len(C),edges)
                cached[P]={p:(w,tuple(ids[k] for k in t if k<len(ids)))
                           for p,(w,t) in table.items()}
            if cached[P]:D[choice]=cached[P]
        factors.append((S,D))
    return reduce_factors(factors,domains,stats)
