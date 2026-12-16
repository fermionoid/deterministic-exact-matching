"""Independent finite oracles for signed.py. Python 3.11+, standard library."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod
from random import Random
from signed import _adj, _value, correction, greedy_extra, solve


def exhaustive(n, edges, extra):
    # Independent subset search. The returned values are the exact positive
    # Vandermonde sums, so an incorrect sign can be detected on a yes-instance.
    inc = [[] for _ in range(n)]
    for i,(u,v,_) in enumerate(edges):
        inc[u].append((i,v))
        inc[v].append((i,u))
    table = Counter()
    def visit(free, red, endpoints):
        if not free:
            key=red, len(endpoints)//2
            table[key]+=prod(abs(y-x) for x,y in combinations(endpoints,2))
            return
        u=min(free)
        for i,v in inc[u]:
            if v in free:
                visit(free-{u,v},red+edges[i][2],
                      endpoints+([u,v] if i in extra else []))
    visit(set(range(n)),0,[])
    return table


def check(n,edges,extra,cnt):
    truth=exhaustive(n,edges,extra)
    m=len(edges)
    for r in range(n//2+1):
        js=[j for x,j in truth if x==r]
        upper=min(n//2,len(extra))
        for j in range(upper+1):
            plan=correction(n,edges,extra,r,j)
            raw=correction(n,edges,extra,r,j,False)
            val=_value(n,_adj(n,edges,extra,j),r,j,(1<<m)-1,plan,m)
            assert val==truth[r,j], (n,edges,extra,r,j,val,truth[r,j])
            cnt['layers']+=1
            cnt['reduced_rank']+=int(len(plan[1])<len(raw[1]))
            cnt['walsh_layers']+=int(bool(plan[1]))
        ans=solve(n,edges,r,extra,budget=None,rank_cap=None)
        assert ans['answer']==('yes' if js else 'no')
        cnt['targets']+=1
        if js:
            ids=ans['matching']
            assert len(set(ids))==n//2 and len(set(ids)&extra)==min(js)
            assert sorted(t for i in ids for t in edges[i][:2])==list(range(n))
            assert sum(edges[i][2] for i in ids)==r
            cnt['witnesses']+=1
        small=solve(n,edges,r,extra,budget=1,rank_cap=0,recover=False)
        assert small['answer']=='unknown' or small['answer']==ans['answer']
        cnt['inconclusive_at_cap']+=int(small['answer']=='unknown')
    cnt['graphs']+=1


def dense(h=12, red=8, j=3, recover=True):
    # Each solution tested at j exposes j disjoint red pairs. There are
    # 8 perfect matchings of six points avoiding their three original pairs.
    assert j==3 and red>=j
    n=2*h
    edges=[(2*i,2*i+1,int(i<red)) for i in range(h)]
    edges.extend((i,l,0) for i,l in combinations(range(n),2) if i//2!=l//2)
    extra=set(range(h,len(edges)))
    expected=0
    for inds in combinations(range(red),3):
        v=[x for i in inds for x in (2*i,2*i+1)]
        expected+=8*prod(y-x for x,y in combinations(v,2))
    ans=solve(n,edges,red-j,extra,budget=j,rank_cap=0,recover=recover)
    assert ans["answer"]=="yes" and ans["used"]==j
    assert ans["tested"][-1][-1]==expected
    return dict(n=n,r=red-j,candidates=len(extra),triples=comb(len(extra),3),
                answers_at_three=8*comb(red,3),certificate=expected,
                witness=ans.get('matching'))


def run(kind,seed,count):
    assert __debug__
    rng=Random(seed)
    cnt=Counter()
    if kind=='all4':
        for i in range(seed,seed+count):
            x=i
            edges=[]
            for a,b in combinations(range(4),2):
                x,c=divmod(x,3)
                if c:edges.append((a,b,c-1))
            extra={i for i in range(len(edges)) if rng.randrange(2)}
            check(4,edges,extra,cnt)
    elif kind=='random':
        for i in range(count):
            n=6 if i%3 else 8
            edges=[(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
                   if rng.random()<.55]
            if edges:edges+= [rng.choice(edges)]
            rng.shuffle(edges)
            extra=set(rng.sample(range(len(edges)),min(3,len(edges))))
            check(n,edges,extra,cnt)
    elif kind=='dense':
        return dense(seed,count,3,seed<=12)
    elif kind=='rank':
        for h in range(seed,seed+count):
            edges=[(i,i+h,1) for i in range(h)]+[(i,i+1,0) for i in range(2*h-1)]
            for r in range(h+1):
                raw=correction(2*h,edges,set(),r,0,False)
                fixed=correction(2*h,edges,set(),r,0)
                assert 2*len(raw[1])==h-h%2 and len(fixed[1])==0
                ans=solve(2*h,edges,r,(),budget=0,rank_cap=0)
                assert (ans['answer']=='yes')==(r==0 or r%2==h%2)
                cnt['targets']+=1
            cnt['graphs']+=1
        check(0,[],set(),cnt)
        check(4,[(0,2,1),(1,3,0),(0,2,0)],{0,2},cnt)
        g=[(i,j,(i+j)%2) for i,j in combinations(range(6),2)]
        check(6,g,greedy_extra(g),cnt)
    else:
        raise ValueError(kind)
    return dict(cnt)


if __name__=='__main__':
    import sys
    print(run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3])))
