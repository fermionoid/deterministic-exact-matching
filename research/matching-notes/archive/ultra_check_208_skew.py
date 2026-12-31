"""Round 208 section 3. Test signed Pfaffian using the ordered physical slots."""
from itertools import product,combinations
from math import prod
from functools import lru_cache

def matchings(V):
    if not V:
        yield ()
    else:
        a=V[0]
        for i,b in enumerate(V[1:],1):
            for rest in matchings(V[1:i]+V[i+1:]):
                yield ((a,b),)+rest

def single(M,N):
    t={i:j for a,b in M for i,j in [(a,b),(b,a)]}
    u={i:j for a,b in N for i,j in [(a,b),(b,a)]}
    x=0;seen=set()
    while x not in seen:
        seen.add(x);seen.add(t[x])
        x=u[t[x]]
    return len(seen)==2*len(M)

def pf(n,edges):
    # Pf recursion along the first surviving slot (integer weights).
    nbr=[[] for _ in range(n)]
    for a,b,c in edges:
        if a>b:a,b,c=b,a,-c
        if c:nbr[a].append((b,c))
    @lru_cache(None)
    def ev(mask):
        if not mask:return 1
        a=(mask&-mask).bit_length()-1
        mask^=1<<a
        return sum(((-1)**((mask&((1<<b)-1)).bit_count()))*w*ev(mask^(1<<b))
                   for b,w in nbr[a] if mask>>b&1)
    return ev((1<<n)-1)

def makeQ(D,S,e):
    edges=[]
    for i,(a,b) in enumerate(D):
        if S>>i&1:
            if e>>i&1:a,b=b,a
            edges+= [(2*a,2*b,1),(2*a+1,2*b+1,-1)]
        else:
            edges+= [(2*a,2*a+1,0),(2*b,2*b+1,0)]
    return edges

def walk(P,Q):
    maps=[{u:(v,d,s) for a,b,d in X for u,v,s in [(a,b,1),(b,a,-1)]} for X in [P,Q]]
    unused=set(maps[0])
    while unused:
        x=min(unused)
        s=0
        eta=-1
        while x in unused:
            for t in [0,1]:
                unused.remove(x)
                x,d,e=maps[t][x]
                s+=d
                eta*=e
        yield s,eta

def submasks(S):
    s=S
    while True:
        yield s
        if not s:return
        s=(s-1)&S

def eval_switch(P,Q,m,y):
    return pf(4*m,[(a,b,y**(d+1)) for a,b,d in P+Q])

def verify(D,P,show):
    m=len(D)
    y=1<<(2*m+4)
    scale=y**(2*m)
    assert eval_switch(P,[],m,y)==-scale
    targets={k:[] for k in range(1,m+1,2)}
    ntest=0
    for S in range(1<<m):
        k=S.bit_count()
        ends=sorted(x for i,ab in enumerate(D) if S>>i&1 for x in ab)
        ok=bool(S) and all((a-b)%2 for a,b in zip(ends,ends[1:]+ends[:1]))
        seen=set()
        good0=set()
        for e in submasks(S):
            Q=makeQ(D,S,e)
            sig=tuple(walk(P,Q))
            seen.add(tuple(sign for d,sign in sig))
            assert sum(d for d,sign in sig)==0 and prod(b for a,b in sig)==(-1)**(k+1)
            if all(t==1 for d,t in sig):good0.add(e)
            E=sum(max(d,0) for d,t in sig)
            assert ok==(E==k and all(d!=0 or t==1 for d,t in sig))
            expected=y**(2*m-E)*prod((1+t*y**d if d>=0 else y**(-d)+t) for d,t in sig)
            assert eval_switch(P,Q,m,y)==-expected
            ntest+=1
        assert len(seen)==1<<(len(sig)-1)
        if k%2:
            assert good0
            targets[k].append((S,{u for u in range(1<<m) if (u&S) in good0}))
        else:assert not good0
    # Verify one simultaneous multivariate interpolation point per D.
    z=[i+2 for i in range(m)]
    direction=0b101010
    denom=prod(1+t for t in z)
    lhs=sum(eval_switch(P,makeQ(D,S,direction),m,y)*prod(z[i] for i in range(m) if S>>i&1) for S in range(1<<m))
    edges=[(a,b,denom*y) for a,b,d in P]
    for i,ab in enumerate(D):
        t=denom//(z[i]+1)
        for s in [0,1]:
            for a,b,d in makeQ([ab],s,(direction>>i)&1):
                edges.append((a,b,t*z[i]**s*y**(d+1)))
    assert pf(4*m,edges)==denom**(2*m-1)*lhs
    misses=[]
    for k,groups in targets.items():
        if set.intersection(*(g for s,g in groups)):continue
        misses.append(k)
        if show:
            for t in range(2,len(groups)+1):
                ex=next((C for C in combinations(groups,t) if not set.intersection(*(g for s,g in C))),None)
                if ex:break
            print('orientation conflict m=',m,'k=',k,'D=',D,'subsets/valid global directions',[(s,sorted(g)) for s,g in ex])
    return ntest,misses

def test(m):
    F=[(2*i,2*i+1) for i in range(m)]
    G=[(2*i,(2*i-1)%(2*m)) for i in range(m)]
    P=[(2*a+t,2*b+t,0) for t,M in enumerate([F,G]) for a,b in M]
    cnt=[0,0]
    fail=[0,0]
    trials=0
    for D in matchings(tuple(range(2*m))):
        if not (single(D,F) and single(D,G)):continue
        bip=int(all((a-b)%2 for a,b in D))
        cnt[bip]+=1
        hits,bad=verify(D,P,not fail[bip])
        trials+=hits
        if bad:fail[bip]+=1
    print('m, P1F [nonbip,bip], individual tests, #no global orientation on some odd layer',m,cnt,trials,fail)

if __name__=='__main__':
    for m in range(2,6):test(m)

def certificates():
    F=[(2*i,2*i+1) for i in range(5)]
    G=[(2*i,(2*i-1)%10) for i in range(5)]
    P=[(2*a+t,2*b+t,0) for t,M in enumerate([F,G]) for a,b in M]
    for D,rows in [
       (((0,3),(1,4),(2,7),(5,8),(6,9)),[(11,-1,8),(13,1,9),(25,1,1)]),
       (((0,2),(1,4),(3,6),(5,8),(7,9)),[(11,-1,8),(14,-1,10),(26,-1,2)])]:
        assert single(F,D) and single(G,D)
        for s,sign,X in rows:
            for x in range(32):
                expected=sign*(-1)**(x&X).bit_count()
                assert [t for d,t in walk(P,makeQ(D,s,x))]==[expected]*2
            print("set, default, change mask",s,sign,X)

if __name__=='__main__':certificates()
