"""Boolean degree and exact binomial probability comparisons."""
from random import Random
from math import comb
from collections import Counter


def degree(table):
    # Mobius transform over F2 returns all ANF coefficients.
    A=table[:]
    l=len(A).bit_length()-1
    for j in range(l):
        for m in range(len(A)):
            if (m>>j)&1:
                A[m]^=A[m^(1<<j)]
    return max((m.bit_count() for m,b in enumerate(A) if b),default=-1)


def series(C,s,p):
    # Build (1+z)^g by literal truncated multiplication of signs.
    values=1
    mask=(1<<p)-1
    h=0
    for i,row in enumerate(C):
        if not s>>i&1:
            continue
        if (row&s).bit_count()&1:
            # Recurrence for division by (1+z) in characteristic two.
            for j in range(1,p):
                values ^= ((values>>(j-1))&1)<<j
            h-=1
        else:
            values^=values<<1
            values &= mask
            h+=1
    return values,h


def audit(C,K,p,stats):
    rows=[0]
    for v in K:
        rows.extend([x^v for x in rows])
    assert len(set(rows))==len(rows)
    tab=[]
    for s in rows:
        assert s.bit_count()%2==0
        A,g=series(C,s,p)
        assert all((A>>(1<<j)&1)==(g%p>>j&1) for j in range(p.bit_length()-1))
        stats['negative_g']+=g<0
        tab.append((A,g))
    for j in range(p):
        assert degree([(A>>j)&1 for A,g in tab])<=j
    vals=[int(g%p==0) for _,g in tab]
    d=degree(vals)
    assert d<=p-2
    stats['instances']+=1
    stats['degree_sharp']+=d==p-2
    if len(K)>=p-1:
        assert sum(vals)%2==0 and sum(vals)>=2
        stats['parity_cases']+=1
    elif sum(vals)==1:
        stats['too_small']+=1


def degree_test():
    stat=Counter()
    for h,p in ((3,4),(4,4)):
        K=[1+(1<<i) for i in range(1,h)]
        for mat in range(1<<(h*h)):
            C=[(mat>>(i*h))&((1<<h)-1) for i in range(h)]
            audit(C,K,p,stat)
    rng=Random(7101)
    for p in (2,4,8,16):
        for _ in range(60):
            h=rng.randint(7,13)
            # Even generating vectors, mixed by elementary operations.
            K=[(1<<i)^(1<<(i+1)) for i in range(h-1)]
            for _ in range(30):
                i,j=rng.sample(range(len(K)),2)
                K[i]^=K[j]
            K=K[:rng.randint(3,10)]
            C=[rng.getrandbits(h) for i in range(h)]
            audit(C,K,p,stat)
    print("degree",dict(stat),flush=True)


def exact_bounds():
    assert 65**40<2*64**40
    assert 3**5*4<4**5
    assert 257**25<2**(2*128) and 259**25<4*257**25
    assert 17**11<2*16**11
    assert 33**22<2**(3*22+3*16) and 35**22 < (2**3)*33**22
    for q in range(2,81):
        p=1<<(64*q-1).bit_length()
        l=p+q-1
        # compare exact probabilities with all small sets E,F
        N=sum(comb(2*l,j) for j in range(q+1))
        assert 2*N*N*(1<<q)*3**l*(2*l+1) < 4**l
        p=1<<(16*q-1).bit_length()
        l=p+q-1
        k=(l+1)//2
        # integer upper bound for the fixed-left-side count
        volume=sum(comb(2*k+l,j) for j in range(q))
        assert 2*volume*(1<<(l-k)) < comb(l,l-k)
    print("exact bounds q=2..80")
    # Reducing p while retaining the old union bound need not suffice.
    q,p=2,32
    l=p+q-1
    N=sum(comb(2*l,j) for j in range(q+1))
    assert 2*N*N*(1<<q)*3**l>4**l
    print("old unrefined bound exceeds one for q=2,p=32")


if __name__=="__main__":
    degree_test()
    exact_bounds()
