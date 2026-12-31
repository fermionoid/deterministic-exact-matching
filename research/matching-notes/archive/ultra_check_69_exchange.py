"""Independent tests of the half-size statement, exchanges and projection."""
from itertools import combinations
from collections import Counter
from operator import xor
from functools import reduce
from random import Random


def total(S):
    return reduce(xor,S,0)


def reduce_by(x,basis):
    for p in sorted(basis,reverse=True):
        if x>>p&1:
            x^=basis[p]
    return x


def pivots(S):
    M={}
    for x in S:
        x=reduce_by(x,M)
        if x:
            M[x.bit_length()-1]=x
    return M


def affine(X):
    return len(pivots(x^X[0] for x in X))


def exact(P):
    # Enumerate by four local possibilities; for each sum keep a witness
    # with minimum number of exceptional pairs.
    n=len(P)
    dp={(0,0):()}
    for i,(x,y) in enumerate(P):
        nxt={}
        for (k,z),ids in dp.items():
            for take,t in ((1,x),(1,y),(0,0),(2,x^y)):
                if not k+take<=n<=k+take+2*(n-1-i):
                    continue
                rep=ids+((i,take),) if take!=1 else ids
                key=(k+take,z^t)
                if key not in nxt or len(nxt[key])>len(rep):
                    nxt[key]=rep
        dp=nxt
    return {z:ids for (k,z),ids in dp.items()}


def audit(P,rep,rng,stats):
    n=len(P)
    h=len(rep)
    d=affine([x for p in P for x in p])
    assert d>n and h
    I=dict(rep)
    B=pivots(x^y for i,(x,y) in enumerate(P) if i not in I)
    assert len(B)==n-h
    X=[reduce_by(x,B) for i,sel in rep if sel==2 for x in P[i]]
    Y=[reduce_by(y,B) for i,sel in rep if sel==0 for y in P[i]]
    assert len(X)==len(Y)==h
    assert h//2<=min(affine(X),affine(Y))
    assert affine(X+Y)<=h+(d-n)
    for k in range(1,h):
        sig={total(c) for c in combinations(X,k)}
        assert not any(total(c) in sig for c in combinations(Y,k))
    stats['proper_exchange_test']+=1
    stats['projection_nonzero']+=n>h
    for _ in range(3):
        rng.shuffle(Y)
        V=[x^y for x,y in zip(X,Y)]
        W=pivots(V)
        assert len(W)==h-int(total(V)==0)
        labels=[reduce_by(x^X[0],W) for x in X]
        assert len(set(labels))<=1<<(d-n+1)
        # Check the forbidden half property via the actual vector values.
        tab={0:0}
        for i,v in enumerate(V):
            for z,mask in tuple(tab.items()):
                if z^v not in tab:
                    tab[z^v]=mask|(1<<i)
        for size in range(2,h+1,2):
            for J in combinations(range(h),size):
                if total(labels[j] for j in J):
                    continue
                bits=tab[total(X[j] for j in J)]
                assert sum(bits>>j & 1 for j in J)*2!=size
                stats['forbidden']+=1


def ten(rng):
    P=[(0,1),(253,255),(201,205),(185,177),(165,181),(229,197),
       (153,217),(598,726),(1535,1279),(1409,1150)]
    X=[x for p in P for x in p]
    V=[x^y for x,y in P]
    assert affine(X)==11 and len(set(X))==20
    assert V==[1<<j for j in range(9)]+[511]
    assert not total(X)
    choices=Counter()
    sol=[]
    for J in combinations(range(20),10):
        choices[total(X[i] for i in J)]+=1
        if total(X[i] for i in J)==124:
            sol.append(J)
    assert sum(choices.values())==184756
    first=(0,1,2,3,14,15,16,17,18,19)
    assert sol==[first,tuple(i for i in range(20) if i not in first)]
    print("10 pairs","solutions",sol,"sum histogram",dict(sorted(Counter(choices.values()).items())))
    R=exact(P)
    assert set(R)==set(choices) and len(R[124])==10
    print("target count by minimum exceptions",dict(sorted(Counter(map(len,R.values())).items())))
    stats=Counter()
    for i in range(50):
        audit(P,R[124],rng,stats)
    print("10 pair exchange audit",dict(stats))


def other(rng):
    stats=Counter()
    for it in range(240):
        n=rng.randint(4,9)
        dep=it%2
        r=n-dep
        V=[1<<i for i in range(r)]
        if dep:
            V.append((1<<r)-1)
        shift=rng.randrange(1<<(n+5))
        heads=[shift^rng.randrange(1<<(n+rng.randint(1,3))) for _ in V]
        P=[(x,x^v) for x,v in zip(heads,V)]
        d=affine([x for p in P for x in p])
        if d<=n:
            continue
        stats['families']+=1
        stats['dependent']+=dep
        R=exact(P)
        # Exhaustive original-column check; collect minimum h for every y.
        X=[x for p in P for x in p]
        best={}
        for J in combinations(range(2*n),n):
            z=total(X[i] for i in J)
            h=sum((2*i in J)==(2*i+1 in J) for i in range(n))
            best[z]=min(best.get(z,n+1),h)
        assert best=={z:len(rep) for z,rep in R.items()}
        stats['targets']+=len(R)
        # Audit distinct exchange patterns, not every direction on good pairs.
        reps={s for s in R.values() if s}
        for s in sorted(reps):
            audit(P,s,rng,stats)
            stats[len(s)]+=1
    print("generated",dict(stats))


if __name__=="__main__":
    rng=Random(6901)
    ten(rng)
    other(rng)
