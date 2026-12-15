"""Exercise the two entry points, including nontrivial calls from pinned parents."""
import sys
from itertools import combinations
from collections import Counter
from random import Random
import odd_joins as odd
import dyadic_joins as dy

def score(E,x):
    assert x is not None and 0<=x<1<<len(E)
    total=0
    V=set()
    for i,(a,b,w) in enumerate(E):
        if x>>i&1:
            V.symmetric_difference_update([a])
            V.symmetric_difference_update([b])
            total+=w
    return V,total

def run(label,n,E,T,t,q,p=None,expect=()):
    stats={}
    f=dy.solve if p is None else odd.solve
    rest=[] if p is None else [p]
    y=f(n,iter(E),T,t,q,*rest,stats)
    V,v=score(E,y)
    assert V=={i for i in range(T.bit_length()) if T>>i&1} and (v-t)%q==0
    assert all(stats.get(k,0)>0 for k in expect),stats
    print(label,'selected',y.bit_count(),'stats',stats,flush=True)
    return y

def dyadic():
    for q in (16,32,64):
        E=[(i,i,1) for i in range(q-1)]
        x=run(('old family',q),q-1,E,0,q-1,q,expect=['high_poly' if q>=32 else 'high'])
        assert x==(1<<(q-1))-1
    x=run('lambda-zero',2,[(0,1,1)]*31,3,31,32,expect=['high_poly'])
    assert x==(1<<31)-1

    # A projected loop is forced to one. Two previously different columns now
    # become complementary, then divide; a bridge is forced to one separately.
    h=1<<100
    E=[(h,0,1),(h,0,4),(h,0,2),(1,2,-5)]+[(i,i,2) for i in range(3,33)]
    x=run('pin and re-coalesce',h+1,E,6,60,64,expect=['loop','simple','high_poly'])
    assert x==(1<<34)-1-4
    E=[(0,1,1)]*3+[(2,3,5),(3,4,1),(4,2,0)]+[(i,i,4) for i in range(5,35)]
    x=run('pair, forced third, complement',35,E,24,127,128,expect=['pair','simple','high_poly'])
    assert (x&7).bit_count()==2 and ((x>>3)&7)==5 and x>>6==(1<<30)-1
    E=[(x,y,1) for x,y in combinations(range(4),2)]+[(i,i,4) for i in range(4,35)]
    x=run('K4 then two divisions',35,E,0,127,128,expect=['simple','high_poly'])
    assert (x&63).bit_count()==3 and x>>6==(1<<31)-1
    W=1<<1200
    E=[(i,i,W) for i in range(31)]
    x=run('deep dyadic',31,E,0,-W,32*W,expect=['simple','high_poly'])
    assert x==(1<<31)-1

def odd_cases():
    N=1<<500
    E=[(N-1,0,1),(N-1,0,6),(N-1,0,3)]+[(i,i,3) for i in range(7)]
    for t in (1,4,7):
        x=run(('odd pin and complement',t),N,E,0,t-9*(1<<300),9,3,['small','pack'])
        assert x&1 and (x&6).bit_count()==1
    # 32 independent triangles whose edge values must alternate at terminals.
    E=[];T=0
    for j in range(32):
        a,b,c=3*j,3*j+1,3*j+2
        E.extend([(a,b,2),(b,c,1),(a,c,0)])
        T|=(1<<b)|(1<<c)
    for t in [0,7]:
        run(('odd 32 triangles',t),96,E,T,t,9,3,['pack'])
    run('true above threshold',1,[(0,0,1)]*1792,0,8,9,3,['pack'])
    s=3**2048
    run('deep odd',8,[(i,i,s) for i in range(8)],0,-s,3*s,3,['divide','pack'])
    stats={}
    assert odd.solve(N,[(0,0,s)],0,2*s,3*s,3,stats) is None and stats['divide']==2048
    assert odd.solve(N,[(0,0,s)],1<<700,2*s,3*s,3) is None
    assert odd.solve(0,[],0,-1,1,3)==0
    for q,p in [(2,3),(9,5),(0,3),(1,1),(4,2),(-9,3)]:
        try:odd.solve(0,[],0,0,q,p)
        except ValueError:pass
        else:raise AssertionError((q,p))
    try:odd.solve(1,[(0,0,3)]*32,0,1,9,9)
    except AssertionError as e:print('outside promise p=9',e)

def diff():
    counts=Counter()
    rng=Random(149)
    for j in range(550):
        n=rng.randrange(1,8)
        E=[(rng.randrange(n),rng.randrange(n),rng.choice([rng.randint(-30,30),0,-1,3**350-5,-(1<<789)])) for _ in range(rng.randrange(14))]
        q,p=rng.choice([(1,3),(3,3),(9,3),(27,3),(81,3),(25,5),(49,7),(11,11),(32,None),(64,None)])
        U={(0,0)}
        for a,b,w in E:
            U|={(T^(1<<a)^(1<<b),(v+w)%q) for T,v in U}
        T=rng.choice(sorted(U))[0] if j%4 else rng.randrange(1<<n)
        for t in range(q):
            fn=odd.solve if p else dy.solve
            kw=dict(p=p) if p else {}
            y=fn(n,E,T,t-q*(1<<511),q,stats=counts,**kw)
            assert (y is not None)==((T,t) in U)
            if y is not None:
                V,v=score(E,y)
                assert T==sum(1<<i for i in V) and v%q==t
                counts['yes']+=1
            counts['calls']+=1
    print('DP comparison',counts)

if __name__=='__main__':
    sys.setrecursionlimit(70)
    dyadic()
    odd_cases()
    diff()

def lifted_long():
    # A single charged column on a 434-edge physical cycle. The 433 tree
    # edges each contribute 3, so ignoring their high digit would miss t=4.
    k=433
    E=[(0,k,1)]
    for i in range(k):
        E.extend((i,i+1,w) for w in (3,6,3))
    for j in range(31):
        E.extend([(k+1+2*j,k+2+2*j,1)]*2)
    ans=run('long higher-digit path',k+63,E,0,4,9,3,['pack'])
    assert ans==1+sum(1<<(3*i+1) for i in range(k))

if __name__=='__main__':
    lifted_long()
