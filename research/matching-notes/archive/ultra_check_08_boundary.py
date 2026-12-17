"""Exhaust the signed boundary transform and the rank lemma separately from the DP."""
from itertools import combinations,product
from collections import defaultdict,Counter
from functools import lru_cache
from random import Random


def boundary_cost(n,E,x):
    b=c=0
    for i,(a,u,w) in enumerate(E):
        if x&(1<<i):
            b^=(1<<a)^(1<<u)
            c+=w
    return b,c


def rank_in_graph(n,E,mask):
    comp=list(range(n))
    value=0
    for i,(u,v,_) in enumerate(E):
        if mask&(1<<i):
            a,b=comp[u],comp[v]
            if a==b:
                value+=1
            else:
                comp=[a if j==b else j for j in comp]
    return value


@lru_cache(None)
def rows(m,d):
    mon=[sum(1<<v for v in chosen) for deg in range(d+1) for chosen in combinations(range(m),deg)]
    return [sum(1<<i for i,a in enumerate(mon) if x&a==a) for x in range(1<<m)]


def check(n,E,stats,all_bases=True):
    m=len(E)
    goal=defaultdict(list)
    fees=[]
    ab=[]
    negative=sum(1<<i for i,(u,v,c) in enumerate(E) if c<0)
    nonzero=sum(1<<i for i,(u,v,c) in enumerate(E) if c)
    boundary_of_negative=boundary_cost(n,E,negative)[0]
    for x in range(1<<m):
        odd,c=boundary_cost(n,E,x)
        fees.append(c)
        ab.append(sum(abs(w) for i,(u,v,w) in enumerate(E) if (x>>i)&1))
        goal[odd].append(x)
    stats['inputs']+=1
    stats['even sets']+=len(goal[0])
    stats['nonconservative input']+=int(min(fees[x] for x in goal[0])<0)
    for T,domain in goal.items():
        minimum=min(fees[x] for x in domain)
        target=T^boundary_of_negative
        assert min(ab[x] for x in goal[target])-ab[negative]==minimum
        stats['feasible boundaries']+=1
        for J in domain:
            if fees[J]!=minimum:
                continue
            stats['base choices']+=1
            signed=[(a,b,-w if (J>>i)&1 else w) for i,(a,b,w) in enumerate(E)]
            F=sum(1<<i for i,(_,_,w) in enumerate(signed) if w<0)
            assert F==((J^negative)&nonzero)
            assert rank_in_graph(n,E,F)==0
            val={}
            for s in goal[0]:
                b,c=boundary_cost(n,signed,s)
                assert b==0 and c==fees[J^s]-minimum and c>=0
                val[s]=(c<<m)+s
            for d in range(min(m,3)+1):
                features=rows(m,d)
                span={0}
                for s in sorted(val,key=val.get):
                    v=features[s]
                    if v in span:
                        continue
                    span|={v^a for a in span}
                    stats['mandatory']+=1
                    r=rank_in_graph(n,E,s|F)
                    assert r<=d,(E,J,s,d,r)
                    for z in val:
                        if z and not z&~(s|F):
                            assert val[s^z]<val[s]
                            stats['strict decreases']+=1
            if not all_bases:
                break


def attack():
    # Feasible T=V joins can all be larger than n/2 even with a PM in the graph
    # if one imposes the degree-one predicate x_1.
    E=[(0,1,1),(1,2,1),(1,3,1),(2,3,1)]
    masks=[x for x in range(16) if boundary_cost(4,E,x)[0]==15]
    assert masks==[7,9]
    for M in (0,1,1<<600):
        scores={x:(1+M)*bin(x).count('1') for x in masks}
        assert min(scores,key=scores.get)==9 and min((x for x in masks if x&2),key=scores.get)==7
    print('T=V',masks,'qualified',[x for x in masks if x&2])
    for r in [2,5,11]:
        E=[(i,i+1,1-(i%2)) for i in range(2*r-1)]
        assert boundary_cost(2*r,E,(1<<len(E))-1)==(1+(1<<(2*r-1)),r)
        print('zero-separated positives: |T|,negative components',2,r)


if __name__=='__main__':
    attack()
    s=Counter()
    for n in range(1,4):
        pool=[(a,b,w) for a in range(n) for b in range(a,n) for w in (-1,0,1)]
        for m in range(4):
            for E in product(pool,repeat=m):
                check(n,E,s)
    print('ordered multigraphs',sorted(s.items()),flush=True)
    s.clear()
    for weights in product([None,-1,0,1],repeat=6):
        edges=[(a,b,w) for (a,b),w in zip(combinations(range(4),2),weights) if w is not None]
        check(4,edges,s)
    print('4-vertex simple',sorted(s.items()),flush=True)
