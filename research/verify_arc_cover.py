"""Independent finite checks for arc-cover.md. No LP solver is used."""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations
from math import comb
from random import Random
from arc_cover import (lightest, prune, rounded, layers,
                       check_certificate, fractional)


def negative(n, arcs):
    """Enumerate all simple negative cycles by their minimum vertex."""
    rows = [[] for _ in range(n)]
    for i,(u,v,c) in enumerate(arcs):
        rows[u].append((v,c,i))
    def walk(start,u,seen,weight,path):
        for v,c,e in rows[u]:
            if v == start:
                if weight+c < 0:
                    yield path+(e,)
            elif v>start and v not in seen:
                yield from walk(start,v,seen|{v},weight+c,path+(e,))
    for root in range(n):
        yield from walk(root,root,{root},0,())


def exact(cycles, m):
    """Enumerate subsets by size. Bit i in column e records cycle i using e."""
    mask = [0]*m
    total = 0
    for j,c in enumerate(cycles):
        total |= 1<<j
        for e in c:
            mask[e] |= 1<<j
    choices = [x for x in set(mask) if x]
    for k in range(m+1):
        for group in combinations(choices,k):
            z = 0
            for a in group:
                z |= a
            if z==total:
                return k
    raise AssertionError('no cover')


def one(n, arcs, rng):
    cycles = list(negative(n,arcs))
    m = len(arcs)
    z = [rng.randrange(11) for _ in arcs]
    trial = lightest(n,arcs,z)
    if not cycles:
        assert trial is None
    else:
        assert trial[0]==min(sum(z[e] for e in c) for c in cycles)
    opt = exact(cycles,m)
    x,d = fractional(n,arcs)
    assert all(sum(x[e] for e in c)>=d for c in cycles)
    assert sum(x) <= 3*opt*d
    raw = rounded(n,arcs,x,d)
    ans = prune(n,arcs,raw)
    assert check_certificate(n,arcs,raw)
    assert check_certificate(n,arcs,ans)
    ids = set(ans['deleted'])
    assert all(ids.intersection(c) for c in cycles)
    assert all(any(ids.intersection(c)=={e} for c in cycles) for e in ids)
    assert opt<=len(ids)<=ans['cap']
    return Counter(graphs=1,negative=int(bool(cycles)),cycles=len(cycles),
                   raw_opt=int(len(raw['deleted'])==opt),pruned_opt=int(len(ids)==opt))


def tiny(start,count):
    pairs = [(u,v) for u,v in product(range(3),repeat=2) if u!=v]
    stats = Counter()
    rng = Random(4100+start)
    for i in range(start,start+count):
        a = [(u,v,(i//4**j)%4-2) for j,(u,v) in enumerate(pairs) if (i//4**j)%4]
        stats.update(one(3,a,rng))
    return dict(stats)


def randoms(seed,count):
    stats = Counter()
    rng = Random(seed)
    for i in range(count):
        n = 1+i%6
        a = [(u,v,rng.choice([-1,0,1])) for u,v in product(range(n),repeat=2)
             if rng.random()<.30]
        if a and i%3==1:
            u,v,c = rng.choice(a)
            a.extend([(u,v,c),(u,v,-10**25)])
        stats.update(one(n,a,rng))
    return dict(stats)


def example(s,t,w):
    n,a,x,d = layers(s,t,w)
    # Every negative cycle makes just one lap. Enumerate all possible laps
    # independently and give each one with s+1 special steps its exact mass.
    m = len(a)
    assert len(set((u,v) for u,v,c in a))==m
    assert set(Counter(u for u,v,c in a).values())=={w}
    assert set(Counter(v for u,v,c in a).values())=={w}
    # Reference red at tails with some negative arc. All other diagonals blue.
    refs = {u for u,v,c in a if c<0}
    assert all(0<=int(u in refs)+c<=1 for u,v,c in a)
    assert sum(x)==2*s*t and d==s+1
    total = 0
    load = [0]*m
    family = []
    for pos in product(range(w),repeat=6*s):
        c = [j*w*w+u*w+v for j,(u,v) in enumerate(zip(pos,pos[1:]+pos[:1]))]
        gain = sum(a[i][2] for i in c)
        k = sum(x[i] for i in c)
        assert gain==s-k
        if gain<0:
            family.append(c)
            assert k>=d
        if k==d:
            total+=1
            for e in c:load[e]+=1
    assert total == comb(2*s,d)*t**d*(w*w-t)**(s-1)*w**(2*s)
    assert Fraction(total,max(load))==Fraction(sum(x),d)
    assert all(v>0 for v in load)
    cap=exact(family,m)
    assert cap==s*t
    out = rounded(n,a,x,d)
    pruned = prune(n,a,out)
    assert check_certificate(n,a,pruned) and len(pruned['deleted'])>=cap
    return dict(n=n,m=m,cycles=len(family),dual_support=total,
                opt=cap,lp=str(Fraction(sum(x),d)),pruned_size=len(pruned['deleted']))


def cutting(n,t):
    """Force one layer cut, or force the adjusted potential to do the work."""
    if t==0:
        # A single long negative circuit with arc LP mass 1.
        arcs=[(i,(i+1)%n,-1) for i in range(n)]
        x=[1]*n
        r=n//8
    elif t==1:
        # Cheap forward steps, a single negative arc and expensive return
        # shortcuts. A negative cycle needs the whole forward path.
        arcs=[(i,(i+1)%n,-int(i==n-1)) for i in range(n)]
        arcs+=[(u,v,1) for u,v in product(range(n),repeat=2) if u!=v and (u+1)%n!=v]
        x=[1]*n+[0]*(len(arcs)-n)
        r=1
    elif t==3:
        arcs=[(i,(i+1)%n,-1) for i in range(n)]
        x=[1]*n
        r=None
    elif t==2:
        arcs=[(i,(i+1)%n,c) for i in range(n) for c in (-1,-1,-1)]
        x=[1]*len(arcs)
        r=n//8
    else:
        raise ValueError(t)
    out=rounded(n,arcs,x,n,radius=r,verify=False)
    assert not out['heavy']
    if t==1:
        assert not out['layers'] and out['rounding']
    else:
        assert out['layers'] and not out['rounding']
    assert check_certificate(n,arcs,out)
    if t==3:
        assert out['cap']<n
    return {k:v for k,v in out.items() if k not in ('potential','deleted')}


def prefixes(seed,count):
    """Exact integration at all breakpoints of a discrete length-one-half sweep."""
    rng=Random(seed)
    stats=Counter()
    for _ in range(count):
        r=rng.randint(1,5)
        denominator=2*rng.randint(4*r+3,8*r+4)
        length=rng.randrange(8*r+12,30*r+36)
        mass=[rng.randrange((denominator-1)//(4*r+2)+1) for _ in range(length)]
        if sum(mass)<denominator:
            continue
        cost=[rng.choice([-10,-1,0,1]) for _ in mass]
        period=sum(mass)
        starts=[]
        v=0
        for k in mass:
            starts.append(v)
            v+=k
        integral=0
        for base in range(period):
            indices=[i for i,v in enumerate(starts) if (v-base)%period<denominator//2]
            chosen=set(indices)
            jumps=sum(i in chosen and (i-1)%length not in chosen for i in range(length))
            assert jumps<=1
            assert (4*r+2)*sum(mass[i] for i in indices)<denominator*(2*r+2)
            integral+=sum(cost[i] for i in indices)
            stats['windows']+=1
            stats['wrap']+=int(0 in chosen and length-1 in chosen)
        assert 2*integral==sum(cost)*denominator
        stats['cases']+=1
    return dict(stats)



def rotations(seed,count):
    """Check the last-maximum rotation and first crossing in scaled units."""
    rng=Random(seed)
    stats=Counter()
    for j in range(count):
        D=1+rng.randrange(8)
        Q=1+rng.randrange(13)
        k=2*D+1
        n=rng.randrange(3*k,6*k)
        y=[rng.randrange(Q+1) for _ in range(n)]
        w=[rng.choice((-3,-2,-1,0,1,1)) for _ in range(n)]
        a=[c*Q+x for c,x in zip(w,y)]
        if sum(y)<k*Q or sum(a)>=0:
            continue
        prefix=[0]
        for c in a:prefix.append(prefix[-1]+c)
        first=max(range(n+1),key=lambda i:(prefix[i],i))
        assert first<n
        run=cost=pen=0
        hit=False
        for i in range(first,first+n):
            t=i%n
            run+=a[t]
            cost+=w[t]
            pen+=y[t]
            assert run<0
            if not hit and pen>=D*Q:
                assert pen<(D+1)*Q and cost < -D
                hit=True
                stats['wraps']+=int(i>=n)
        assert hit
        stats['eligible']+=1
        stats['at_cap']+=int(Q in y)
        stats['zero_steps']+=int(0 in y)
    return dict(stats)


def run(kind,x=0,y=0,z=0):
    if kind=='tiny':return tiny(x,y)
    if kind=='random':return randoms(x,y)
    if kind=='example':return example(x,y,z)
    if kind=='cut':return cutting(x,y)
    if kind=='rotate':return rotations(x,y)
    if kind=='sweep':return prefixes(x,y)
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
