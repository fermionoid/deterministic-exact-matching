"""Internal checks for the equal split with a unique retained matching."""
from collections import Counter
from itertools import combinations,product
from random import Random

from halves import build,plant,project,peel,dense
from test_response import enumerate_pm
from partitions import target
from blind import shores


def counts(n,edges):
    """Bits of the unmatched set, memoized. Branch only at the least degree."""
    from functools import lru_cache
    adj=[[] for _ in range(n)]
    for u,v,c in edges:
        adj[u].append((v,c))
        adj[v].append((u,c))
    @lru_cache(None)
    def rec(live):
        if not live:return {0:1}
        v=min((i for i in range(n) if live>>i&1),
              key=lambda i:sum((live>>j)&1 for j,_ in adj[i]))
        result=Counter()
        for u,c in adj[v]:
            if live>>u&1:
                for r,z in rec(live^(1<<v)^(1<<u)).items():
                    result[r+c]+=z
        return dict(result)
    return rec((1<<n)-1)


def check(n,es):
    stats=Counter()
    h=n//2
    if len(es)<h:
        assert not list(enumerate_pm(n,es))
        return Counter(excluded=1)
    order,board=build(n,es)
    assert len({(u,v) for u,v,c in board})==len(board)
    assert order==8*(3*len(es)-2*h)
    pm=list(enumerate_pm(n,es))
    old=Counter(sum(es[i][2] for i in m) for m in pm)
    new=counts(order,board)
    assert new=={r:3**h*num for r,num in old.items()}
    stats['built']+=1
    stats['targets']+=h+1
    stats['feasible']+=len(old)
    for m in pm:
        r=sum(es[i][2] for i in m)
        b=plant(n,es,r,m)
        assert len(b)==order==2*sum(b)
        kept=[(u,v,c) for u,v,c in board if b[u]==b[v]]
        deg=Counter(i for u,v,c in kept for i in (u,v))
        assert all(deg[i]==1 for i in range(order) if b[i])
        assert not any(c for u,v,c in kept if b[u])
        assert all(deg[i] in (1,2) for i in range(order) if not b[i])
        assert counts(order,kept)=={r:1}
        ans=peel(order,board,b,r)
        assert project(n,es,r,ans)==sorted(m)
        stats['witnesses']+=1
    return stats


def four(start,count):
    stats=Counter()
    for ix in range(start,start+count):
        es=[(u,v,c-1) for i,(u,v) in enumerate(combinations(range(4),2))
            if (c:=(ix//(3**i))%3)]
        stats.update(check(4,es))
    return dict(stats)


def local(t):
    """All internal edge prescriptions and signed local split cofactors."""
    from test_response import det
    n,edges,offset=dense(2,[(0,1,0)],t)
    s=4*t-1
    a=[[0]*(2*t) for _ in range(2*t-1)]
    for u,v,c in edges[:offset]:
        if v<s:a[v-2*t][u]=1
    assert all(sum(row)==t for row in a)
    forced=0
    for i,row in enumerate(a):
        for j,bit in enumerate(row):
            if not bit:continue
            for exposed in range(2*t):
                if exposed==j:continue
                mate={}
                def augment(r,seen):
                    for col,w in enumerate(a[r]):
                        if not w or col in seen:continue
                        seen.add(col)
                        if col not in mate or augment(mate[col],seen):
                            mate[col]=r
                            return True
                    return False
                assert all(augment(r,{j,exposed}) for r in range(len(a)) if r!=i)
                forced+=1
    if t>4:
        return dict(t=t,forced=forced)
    stats=Counter()
    # Fix the external class to bit zero. A split and its complement
    # have the same local nonvanishing condition.
    for pc in range(2*t):
        selected=tuple(combinations(range(2*t),pc))
        rows=tuple(combinations(range(2*t-1),pc))
        for T in selected:
            off=[j for j in range(2*t) if j not in T]
            for R in rows:
                stats['tested']+=1
                rest=[i for i in range(2*t-1) if i not in R]
                b=[[a[i][j] for j in T] for i in R]
                c=[[a[i][j] for j in off] for i in rest]+[[1]*len(off)]
                if det(b,1000003) and det(c,1000003):
                    assert t-1<=pc<=t+1
                    stats['visible']+=1
                    stats['min_ports']=min(stats.get('min_ports',2*t),pc)
                    stats['max_ports']=max(stats['max_ports'],pc)
    return dict(t=t,forced=forced,**stats)


def cases(seed,count):
    rng=Random(seed)
    stats=Counter()
    for i in range(count):
        n=2*(i%5+1)
        es=[(u,v,rng.randrange(2)) for u,v in combinations(range(n),2)
            if v==u+1 or rng.random()<.21]
        if i%2:es.append(es[0])
        pm=rng.choice(list(enumerate_pm(n,es)))
        r=sum(es[e][2] for e in pm)
        t=4+i%3
        order,ee=build(n,es,t)
        bits=plant(n,es,r,pm,t)
        assert sum(bits)*2==order
        ids=peel(order,ee,bits,r)
        assert project(n,es,r,ids,t)==sorted(pm)
        stats['trials']+=1
        stats['largest']=max(order,stats['largest'])
        stats['most_edges']=max(len(ee),stats['most_edges'])
        if i<9:
            order0,ee0=build(n,es)
            b0=plant(n,es,r,pm)
            perm=list(range(order))
            rng.shuffle(perm)
            other=[0]*order
            for v,u in enumerate(perm):other[u]=bits[v]
            data=[(perm[y],perm[x],c) for x,y,c in ee]
            rng.shuffle(data)
            cert=peel(order,data,other,r)
            assert cert and len(cert)==order//2
            assert target(order0,ee0,b0,r) in (1,1000002)
            stats['shuffled']+=1
    return dict(stats)


def wide(t):
    n=6
    es=[(i,j+3,int(i==0)) for i,j in product(range(3),repeat=2)]
    pm=[0,4,8]
    order,ee=build(n,es,t)
    bits=plant(n,es,1,pm,t)
    ids=peel(order,ee,bits,1)
    assert project(n,es,1,ids,t)==pm
    side,ok=shores(order,ee)
    assert ok
    deg=Counter(v for a,b,c in ee for v in (a,b))
    return dict(n=order,m=len(ee),selected=sum(bits),red=sum(ee[i][2] for i in ids),
                mindegree=min(deg.values()),kept=sum(bits[u]==bits[v] for u,v,c in ee))


def run(kind,x=0,y=0):
    if kind=='four':return four(x,y)
    if kind=='local':return local(x)
    if kind=='cases':return cases(x,y)
    if kind=='wide':return wide(x)
    raise ValueError(kind)


if __name__=='__main__':
    import sys,json
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
