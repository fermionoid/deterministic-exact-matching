"""Small independent oracle and two structured obstructions for leading.py."""
from collections import Counter
from itertools import combinations
from random import Random
from time import perf_counter
from leading import solve, _prices, _prune, _compress, _coefficient, _fourier_iter
from signed import correction


def all_pm(n, edges):
    adj=[[] for _ in range(n)]
    for i,(a,b,_) in enumerate(edges):
        adj[a].append((i,b))
        adj[b].append((i,a))
    def visit(free,matching):
        if not free:
            yield tuple(matching)
            return
        u=min(free)
        for i,v in adj[u]:
            if v in free:
                yield from visit(free-{u,v},matching+[i])
    return list(visit(set(range(n)),[]))


def odd_sign(pm, edges):
    pairs=[z for i in pm for z in edges[i][:2]]
    return sum(x>y for i,x in enumerate(pairs) for y in pairs[i+1:])%2


def check(n, given, custom, counts):
    edges=[(min(u,v),max(u,v),z) for u,v,z in given]
    orig=all_pm(n,edges)
    price=_prices(n,edges,custom)
    counts['instances']+=1
    for r in range(n//2+1):
        counts['targets']+=1
        costs={pm:sum(price[e] for e in pm) for pm in orig if sum(edges[e][2] for e in pm)==r}
        if not n:
            assert solve(n,given,r,price=custom)['matching']==[]
            continue
        keep,es,p,inc,red,bans,_,_=_prune(n,edges,price,r)
        plan=_compress(es,inc,red,bans,r)
        k=2*len(plan[1])
        oldrank=2*len(correction(n,edges,set(),r,0)[1])
        counts['rank_drop']+=int(k<oldrank)
        counts['rank_zero']+=int(k==0)
        counts['old_nonzero_now_zero']+=int(k==0<oldrank)
        counts['nonzero_rank']+=int(k>0)
        reverse={e:i for i,e in enumerate(keep)}
        width=n//2*max(map(len,inc),default=0).bit_length()+1
        shifts=[u*width for u in p]
        predicted=0
        signs=plan[0]
        for pm,c in costs.items():
            if not all(x in reverse for x in pm):
                assert c>min(costs.values())
                continue
            sel=[reverse[x] for x in pm]
            mask=sum(1<<x for x in sel)
            raw=odd_sign(pm,edges)
            predicted+=(-1)**(raw+(mask&signs).bit_count()) << (c*width)
            if c==min(costs.values()):
                counts['minimum_witnesses']+=1
                assert not any(i in bans[j] for i,j in combinations(sel,2))
                phase=((mask | (1<<len(es))) & signs).bit_count()
                phase+=sum(((mask&a).bit_count()%2)*((mask&b).bit_count()%2) for a,b in plan[1])
                assert (phase+raw)%2==0
        z=_coefficient(list(range(n)),es,shifts,signs,r)
        assert z==predicted, ('coefficient',n,given,custom,r)
        # Also force a case where cancellation persists in some characters.
        if k and k<=6 and counts['fourier']<30:
            for chi,_ in _fourier_iter(*plan):
                q=sum((-1)**(odd_sign(pm,edges)+sum(chi>>reverse[x]&1 for x in pm))
                      << (c*width) for pm,c in costs.items() if all(x in reverse for x in pm))
                assert _coefficient(list(range(n)),es,shifts,chi,r)==q
            counts['fourier']+=1
        result=solve(n,given,r,price=custom,rank_cap=6)
        if result['answer']=='unknown':
            assert result['rank']>6
            counts['unknown']+=1
        elif result['answer']=='yes':
            assert tuple(sorted(result['matching'])) in {tuple(sorted(pm)) for pm in costs}
            counts['recovered']+=1
        else:
            assert result['answer']=='no' and not costs
            counts['negative']+=1
        zero=solve(n,given,r,price=custom,rank_cap=0,recover=False)
        assert zero['answer'] in (('yes','unknown') if costs else ('no','unknown'))
        if k==0:
            assert zero['answer']!='unknown'


def ring(t):
    if t<2 or t%2:
        raise ValueError('use an even number of blocks')
    edges=[]
    for i in range(t):
        for a in range(3):
            for b in range(3):
                edges.append((6*i+a,6*i+3+b,int(i<t//2)))
        edges.append((6*i+5,6*((i+1)%t),0))
    return edges


def ring_check(t):
    edges=ring(t)
    answers=[]
    for r in sorted({t,3*t//2,t+1}):
        start=perf_counter()
        result=solve(6*t,edges,r,rank_cap=0)
        assert result['rank']==0 and (result['answer']=='yes')==(r in (t,3*t//2))
        assert result['tests']==1
        if result['answer']=='yes':
            ids=result['matching']
            assert sorted(v for e in ids for v in edges[e][:2])==list(range(6*t))
            assert sum(edges[i][2] for i in ids)==r
        answers.append((r,result['answer'],result['rank'],result['cheaper_pairs'],
                        round(perf_counter()-start,3)))
    return dict(t=t,n=6*t,m=len(edges),internal_solutions=6**t,
                full_rank_lower_bound=2*t,observed=answers)


def control():
    g=[(i,j,0) for i in range(3) for j in range(3,6)]
    pm=all_pm(6,g)
    assert sum((-1)**odd_sign(M,g) for M in pm)==0
    good=solve(6,g,0,rank_cap=0)
    assert good['answer']=='yes' and good['rank']==0
    flat=solve(6,g,0,price=[0]*len(g),rank_cap=None)
    assert flat['answer']=='yes' and flat['rank']>=2
    assert solve(6,g,0,price=[0]*len(g),rank_cap=0)['answer'] in ('yes','unknown')
    return dict(plain_signed_sum=0,graded_rank=good['rank'],flat_rank=flat['rank'],flat_tests=flat['tests'])


def run(kind,seed,count):
    assert __debug__
    if kind=='ring':return ring_check(seed)
    if kind=='control':return control()
    rng=Random(seed)
    stats=Counter()
    if kind=='all4':
        for j in range(seed,seed+count):
            edges=[]
            for a,b in combinations(range(4),2):
                j,c=divmod(j,3)
                if c:edges.append((a,b,c-1))
            check(4,edges,None,stats)
    elif kind=='random':
        for i in range(count):
            n=(6,8,10)[i%3]
            edges=[(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
                   if rng.random()<.48]
            if edges and i%2:
                u,v,c=rng.choice(edges)
                edges.extend([(v,u,c),(u,v,1-c)])
            rng.shuffle(edges)
            mode=i%4
            price=(None if mode<=1 else [0 if mode==2 else rng.randrange(-4,5) for _ in edges])
            check(n,edges,price,stats)
    else:raise ValueError(kind)
    return dict(stats)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))))
