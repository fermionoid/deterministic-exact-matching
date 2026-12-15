"""Independent tests of the two public call paths of binary_band.py.
Test dependencies through their public behavior, no project verification code.
"""
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor
from random import Random
import binary_band as bb


def total(seq):
    return reduce(xor,seq,0)


def affine(X):
    if not X:
        return 0
    W={0}
    for x in X:
        W|={w^x^X[0] for w in W}
    return len(W).bit_length()-1


def canonical(m):
    if not m:
        yield (),0
        return
    def grow(X,d):
        if len(X)==m:
            yield X,d
            return
        for i in range(1<<d):
            yield from grow(X+(i,),d)
        yield from grow(X+(1<<d,),d+1)
    yield from grow((0,),0)


def run(X,k,y,oracle,stats):
    rep=bb.solve(iter(X),k,y)
    stats['queries']+=1
    if rep is None:
        assert y not in oracle,(X,k,y)
        stats['no']+=1
    else:
        assert y in oracle and len(rep)==len(set(rep))==k
        assert all(0<=i<len(X) for i in rep)
        assert total(X[i] for i in rep)==y,(X,k,y,rep)
        stats['yes']+=1


def exhaustive():
    stats=Counter()
    for m in range(7):
        for X,d in canonical(m):
            stats['tables']+=1
            assert d==affine(X)
            for k in range(m+1):
                expect={total(J) for J in combinations(X,k)}
                for y in range((1<<d)+1):
                    run(X,k,y,expect,stats)
            for k in (-1,m+1):
                run(X,k,0,set(),stats)
    print("all through six",dict(stats),flush=True)


def profile(X,k,pairs,rest,d,stats,all_y=True):
    # Compute independently by subsets of original indices, not pairing DP.
    best={}
    for J in combinations(range(len(X)),k):
        y=total(X[i] for i in J)
        h=sum((i in J)==(j in J) for i,j in pairs)
        t=sum(j in J for j in rest)
        best[y]=min((h,t),best.get(y,(k+1,k+1)))
    if all_y:
        # Exactly enumerate the affine ambient coset for this weight.
        W={0}
        for x in X:
            W|={w^x^X[0] for w in W}
        targets={w^(X[0] if k%2 else 0) for w in W}
        targets.add(1<<(max(X).bit_length()+10))
    else:
        targets=sorted(best.keys())[:3]+sorted(best.keys())[-3:]+[1<<(max(X).bit_length()+1)]
    for y in sorted(targets):
        a=bb.solve_given(X,k,y,pairs,rest,d,profile=True)
        stats['profiles']+=1
        if a is None:
            assert y not in best,(X,y)
            stats['impossible']+=1
        else:
            L,h,t=a
            assert len(set(L))==len(L)==k
            assert all(0<=i<len(X) for i in L)
            assert total(X[i] for i in L)==y
            assert (h,t)==best[y],(X,k,pairs,y,L,(h,t),best[y])
            assert h==sum((i in L)==(j in L) for i,j in pairs)
            assert t==sum(j in L for j in rest)
            stats['odd_h']+=h%2
            stats['mixed']+=0<t<h
            stats['all_additional']+=t==h and h>0
            stats['max_t']=max(t,stats['max_t'])
            stats['max_h']=max(h,stats['max_h'])
    return best


def fixed_pairs():
    stats=Counter()
    rng=Random(7001)
    for i in range(180):
        k=rng.randrange(2,7)
        defect=i%3==0
        u=0 if defect else rng.randrange(6)
        m=2*k+u
        # translate into widely separated bit positions
        nbits=160 if i%4==0 else 11
        pos=rng.sample(range(nbits),k+4)
        def expand(a):
            return total(1<<pos[j] for j in range(k+4) if a>>j&1)
        v=[1<<j for j in range(k-int(defect))]
        if defect:
            v.append(total(v))
        rng.shuffle(v)
        heads=[rng.randrange(1<<(k+2)) for j in range(k)]
        if i%7==0:
            heads[0]=heads[1]
        raw=[x for j in range(k) for x in (heads[j],heads[j]^v[j])]
        for j in range(u):
            raw.append(rng.randrange(1<<(k+3)) if j%2==0 else raw[-1])
        shift=rng.getrandbits(nbits+1)
        perm=list(range(m))
        rng.shuffle(perm)
        X=[None]*m
        for j,x in enumerate(raw):
            X[perm[j]]=expand(x)^shift
        pairs=[(perm[2*j],perm[2*j+1]) for j in range(k)]
        rest=perm[2*k:]
        d=affine(X)
        if d<k: continue
        stats['tables']+=1
        stats['defect']+=defect
        stats['rest']+=bool(rest)
        best=profile(X,k,pairs,rest,d,stats)
        for y in [next(iter(best)),rng.getrandbits(nbits+2),0]:
            run(X,k,y,best,stats)
            run(X,m-k,y^total(X),{z^total(X) for z in best},stats)
    print("paired",dict(stats),flush=True)
    return stats


def edge_tests():
    # Large bit coordinates, across the half and arbitrary weights.
    stats=Counter()
    X=[(1<<5000)^(1<<(31*j)) for j in range(11)]
    for k in range(12):
        T={total(J) for J in combinations(X,k)}
        for y in (0,1,1<<6000,next(iter(T))):
            run(X,k,y,T,stats)
    print("wide",dict(stats))


if __name__=="__main__":
    exhaustive()
    fixed_pairs()
    edge_tests()
