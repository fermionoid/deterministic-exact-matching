"""Enumerate normalized small matrices and search arbitrary extras."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import reduce
from operator import xor

def tot(values):
    return reduce(xor,values,0)


def oriented(d):
    pairs=list(combinations(range(d),2))
    for f in product(range(3),repeat=len(pairs)):
        u=[0]*d
        for (i,j),v in zip(pairs,f):
            if v==1:
                u[j]|=1<<i
            elif v==2:
                u[i]|=1<<j
        yield tuple(u)


def allcols(d):
    return product(*[[x for x in range(1<<d) if (x>>j)&1==0] for j in range(d)])


def local(U,z,t,s):
    d=len(U)
    for I in combinations(range(d),s):
        mask=tot(1<<i for i in I)
        if 2*((z^tot(U[j] for j in I))&mask).bit_count()==s+t+1:
            return True
    return False


def small(U,z,t):
    # Deliberately omit (t,s)=(2,5).
    return any(local(U,z,t,s) for s in range(t+1,6-t,2))


def basis_reach(U):
    d=len(U)
    R=[{0}]+[set() for _ in range(d-1)]
    for j,u in enumerate(U):
        for x in (u,u^(1<<j)):
            for i in range(d-2,-1,-1):
                R[i+1].update(y^x for y in R[i])
    return R


def audit(d):
    stats=Counter()
    for U in (oriented(d) if d==5 else allcols(d)):
        stats['matrices']+=1
        if small(U,0,0):
            stats['base_yes']+=1
            continue
        if small(U,0,1):
            stats['one_zero_yes']+=1
            continue
        stats['survivors']+=1
        R=basis_reach(U)
        target=(1<<d)-1^tot(U)
        good=[z for z in range(1<<d) if not small(U,z,1)]
        bad2={z for z in range(1<<d) if small(U,z,2)}
        # For an arbitrary solution, record *only the selected extras*.
        # If zero was not selected, it still exists in the input.
        for t in range(d):
            for T in combinations_with_replacement(good,t):
                pool=T if 0 in T else T+(0,)
                if any(x^y in bad2 for x,y in combinations(pool,2)):
                    continue
                stats['remaining_multisets']+=1
                assert (target^tot(T)) not in R[d-1-t],(U,T)
    print("d",d,dict(stats),flush=True)


def needed(U,extras,want):
    d=len(U)
    target=(1<<d)-1^tot(U)
    base=[z for i,u in enumerate(U) for z in (u,u^(1<<i))]
    X=base+extras
    found=Counter()
    for J in combinations(range(len(X)),d-1):
        if tot(X[i] for i in J)!=target:
            continue
        t=sum(i>=2*d for i in J)
        s=sum((2*i in J)==(2*i+1 in J) for i in range(d))
        found[t,s]+=1
    assert set(found)=={want}
    print("necessary",want,"U",U,"extras",extras,"target",target,"solutions",dict(found))


if __name__=="__main__":
    for d in range(1,6):
        audit(d)
    needed([4,1,2,7,7],[0],(0,5))
    needed([4,1,2,0],[0],(1,4))
    needed([4,1,2],[0,0],(2,3))
