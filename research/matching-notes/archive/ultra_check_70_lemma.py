"""The tie in (h,t), whole pairs in Y', affine projection and code bound."""
from itertools import combinations, product
from collections import Counter
from random import Random
from functools import reduce
from operator import xor
import binary_band as bb


def total(vals):
    return reduce(xor,vals,0)


def proj(v,D):
    for bit,x in sorted(D.items(),reverse=True):
        if v>>bit&1:
            v^=x
    return v


def pivots(vals):
    D={}
    for v in vals:
        w=proj(v,D)
        if w:
            D[w.bit_length()-1]=w
    return D


def rank(X):
    return len(pivots(x^X[0] for x in X)) if X else 0


def audit(X,k,y,stats,verbose=False):
    pairs=[(2*i,2*i+1) for i in range(k)]
    rest=list(range(2*k,len(X)))
    d=rank(X)
    assert d>=k and rest
    candidates=[]
    for J in combinations(range(len(X)),k):
        if total(X[i] for i in J)!=y:
            continue
        I=[i for i,(a,b) in enumerate(pairs) if (a in J)==(b in J)]
        t=sum(j in J for j in rest)
        candidates.append((len(I),t,J,I))
    h0,t0,_,_=min(candidates)
    out,h1,t1=bb.solve_given(X,k,y,pairs,rest,d,True)
    assert (h0,t0)==(h1,t1)
    assert total(X[i] for i in out)==y and len(set(out))==len(out)==k
    stats['instances']+=1
    for h,t,J,I in candidates:
        if h!=h0 or not h:
            continue
        D=pivots(X[a]^X[b] for i,(a,b) in enumerate(pairs) if i not in I)
        assert len(D)==k-h
        L=[j for i in I for j in pairs[i]]+rest
        S=[proj(X[j],D) for j in L if j in J]
        Y=[proj(X[j],D) for i in I for j in pairs[i] if j not in J]
        assert len(S)==h and len(Y)==h+t
        assert rank(S+Y)<=h+d-k
        assert rank(Y[:h])>=h//2
        assert rank(S)>=(h-t)//2
        clashes=[]
        for r in range(1,h+1):
            SS={total(c) for c in combinations(S,r)}
            YY={total(c) for c in combinations(Y,r)}
            if SS&YY:
                clashes.append(r)
        if verbose:
            print("y",y,"J",J,"h,t",h,t,"clashes",clashes)
        if t==t0:
            assert not clashes
            stats['minimal']+=1
            stats['odd']+=h%2
            stats['projection']+=bool(D)
            stats['t>0']+=t>0
            stats['t=h']+=t==h
            stats['Y_sub_bad']+=any(rank(A)<h//2 for A in combinations(Y,h))
        else:
            stats['other_t']+=1
            stats['other_clash']+=bool(clashes)


def ties():
    rng=Random(7002)
    stats=Counter()
    for X,k,y in [([0,1,4,6,2,3],2,1),([0,1,0,2,4,8],2,12),
                  ([0,1,4,6,2,6,8],3,9)]:
        audit(X,k,y,stats,True)
    for k in range(1,8):
        # Private coordinates force all k extra columns, h=t=k, b=k.
        X=[u for i in range(k) for u in (0,1<<i)]+[1<<(k+i) for i in range(k)]
        audit(X,k,total(X[2*k:]),stats)
    for _ in range(300):
        k=rng.randint(2,6)
        v=[1<<i for i in range(k)]
        X=[z for i in range(k) for u in [rng.randrange(1<<(k+2))] for z in (u,u^v[i])]
        X.extend(rng.randrange(1<<(k+2)) for _ in range(rng.randrange(1,5)))
        y=total(rng.sample(X,k))
        if rank(X)>k:
            audit(X,k,y,stats)
    print(dict(stats),flush=True)


def codes():
    # Every subspace of the even weight subspace of lengths 2,4,6,8
    # occurs from a row echelon basis on the first n-1 coordinates.
    stats=Counter()
    for n in (2,4,6,8):
        for d in range(n):
            for piv in combinations(range(n-1),d):
                free=[(i,j) for i,x in enumerate(piv)
                      for j in range(x+1,n-1) if j not in piv]
                for mask in range(1<<len(free)):
                    base=[1<<i for i in piv]
                    for p,(i,j) in enumerate(free):
                        if mask>>p&1:
                            base[i]|=1<<j
                    words=[0]
                    for b in base:
                        b|=(b.bit_count()%2)<<(n-1)
                        words += [w^b for w in words]
                    stats['codes']+=1
                    for B in range(1,n//4+2):
                        if 2*(B-1)>n//2: continue
                        if any(B<=w.bit_count()<=n//2 for w in words):
                            continue
                        low=[w for w in words if w.bit_count()<B]
                        t=len(pivots(low))
                        assert len(low)==1<<t and t<=B-1
                        assert 2**(d-t)<=n//2+1
                        stats['avoiding']+=1
    print(dict(stats))


if __name__=="__main__":
    ties()
    codes()
