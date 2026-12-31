"""Independent small-enumeration tests of the deterministic FPT code."""
import binary_fpt as f
from itertools import combinations, combinations_with_replacement
from random import Random
from collections import Counter
import sys
stats=Counter()
rng=Random(7368831)


def mask_brute(C,w,T,t):
    for z in range(1<<len(C)):
        if f.act(T,z)==t and not f.score(C,w,z):
            return z
    return None


def test_mask(C,w,T,t,minimum=True):
    val=f.masks(C,w,T,t)
    brute=mask_brute(C,w,T,t)
    assert (val is None)==(brute is None),(C,w,T,t,val,brute)
    stats['mask yes' if val is not None else 'mask no']+=1
    if minimum:
        S=[(z,f.score(C,w,z)) for z in range(1<<len(C)) if f.act(T,z)==t]
        for upper in [0,1]:
            a=f.side(C,w,T,t,upper)
            good=[z for z,g in S if (g<=0 if upper else g>=0)]
            assert (a is None)==(not good),(C,w,T,t,a,good)
            if a is not None:
                assert a in good and not any(v!=a and v&a==v for v in good)
            stats['side']+=1


def check_minimum():
    for d in range(1,11):
        for _ in range(50):
            n=rng.randrange(d,17)
            x=[rng.randrange(1<<d) for _ in range(n)]
            dp={0:0}
            for v in x:
                for r,b in list(dp.items()):
                    dp[v^r]=min(dp.get(v^r,n+1),b+1)
            for _ in range(20):
                y=rng.randrange(1<<d)
                k=rng.randrange(d+2)
                z=f.minimum(x,y,k)
                assert (z is not None)==(dp.get(y,10000)<=k)
                assert z is None or (f.act(x,z)==y and z.bit_count()<=k)
                stats['minimum']+=1


def general():
    for n in range(1,12):
        for _ in range(400):
            q=rng.randrange(1,7)
            C=[rng.getrandbits(n) for j in range(n)]
            w=rng.getrandbits(n)
            T=[(rng.getrandbits(q)<<1)|1 for j in range(n)]
            t=rng.getrandbits(q)<<1
            test_mask(C,w,T,t)
    for n in range(2,13):
        for _ in range(150):
            C=[0]*n
            for i,j in combinations(range(n),2):
                if rng.randrange(2): i,j=j,i
                C[i]|=1<<j
            w=rng.getrandbits(n)
            T=[rng.randrange(1,16,2) for j in range(n)]
            t=rng.randrange(0,16,2)
            test_mask(C,w,T,t,False)


def instances():
    for n in range(2,7):
        for x in combinations_with_replacement(range(8),n):
            for k in range(1,n//2+1):
                if len(f.Basis(v^x[0] for v in x))<k: continue
                for y in range(8):
                    p=f.reduce_to_masks(x,k,y)
                    v=None if p is None else f.masks(*p[0])
                    expected=any(f.xor(s)==y for s in combinations(x,k))
                    assert (v is not None)==expected
                    if v is not None:
                        sol=p[1](v)
                        assert len(set(sol))==k
                    stats['reduction']+=1
    for n in range(3,19):
        for _ in range(100):
            d=rng.randint(2,n+1)
            k=rng.randint(1,n-1)
            x=[rng.randrange(1<<d) for _ in range(n)]
            if n==2*k and _%2:
                x[-1]=f.xor(x[:-1])
            vals={f.xor(s) for s in combinations(x,k)}
            for y in [rng.choice(tuple(sorted(vals))),rng.randrange(1<<d)]:
                v=f.solve(x,k,y)
                assert (v is not None)==(y in vals),(x,k,y,v)
                assert v is None or (len(v)==len(set(v))==k and f.xor(x[j] for j in v)==y)
                stats['dispatch']+=1


def reservoirs():
    for _ in range(2000):
        n=rng.randint(4,11)
        C=[rng.getrandbits(n)^(1<<j) for j in range(n)]
        C=[v&~(1<<i) for i,v in enumerate(C)]
        w=rng.getrandbits(n)
        m=rng.randint(2,n-1)
        R=(1<<m)-1
        same=rng.getrandbits(1)
        T=[rng.randrange(1,16,2)]*m+[rng.randrange(1,16,2) for j in range(n-m)]
        for i in range(m):
            C[i]=(C[i]&~R)|((R^(1<<i)) if same else 0)
        t=rng.randrange(0,16,2)
        _,free,s0=f.lin(T,t)
        if s0 is None:
            continue
        z=f.reservoir(C,w,T,t,s0,free,R,same)
        brute=mask_brute(C,w,T,t)
        if z is f.FALLBACK:
            stats['R alternative']+=1
        elif z is None:
            assert brute is None
            stats['R no']+=1
        else:
            assert not f.score(C,w,z) and f.act(T,z)==t
            stats['R yes']+=1


if __name__=='__main__':
    tests={'min':check_minimum,'mask':general,'columns':instances,'res':reservoirs}
    for k in sys.argv[1:] or tests:
        tests[k]()
        print(k,stats,flush=True)
