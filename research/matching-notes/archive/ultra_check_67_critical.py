"""2d-2 columns, 2(d-1) ordered independent pairs. Brute versus tiny exceptions."""
from itertools import combinations
from collections import Counter
from random import Random
from operator import xor
from functools import reduce

def total(X):
    return reduce(xor,X,0)

def rank(v):
    piv={}
    for x in v:
        while x:
            j=x.bit_length()
            if j not in piv:
                piv[j]=x
                break
            x^=piv[j]
    return len(piv)

def test(U,stats):
    n=len(U)
    t=1<<n
    X=[x for i,u in enumerate(U) for x in (u,u^(1<<i))]
    assert rank([x^X[0] for x in X])==n+1
    assert rank([X[2*i]^X[2*i+1] for i in range(n)])==n
    # Exhaustive oracle via all four possibilities per pair.
    states={(0,0):0}
    for i,u in enumerate(U):
        nxt={}
        for (k,y),cnt in states.items():
            for amount,w in ((0,0),(1,u),(1,u^(1<<i)),(2,1<<i)):
                if k+amount>n:
                    continue
                key=k+amount,y^w
                nxt[key]=min(nxt.get(key,n+1),cnt+(amount!=1))
        states=nxt
    ans={}
    for size in (0,2,4,6):
        for I in combinations(range(n),size):
            if (total(U[i] for i in I)>>n)!=(size>0):
                continue
            # All subsets on the I positions with exactly half selected,
            # all possible values for singletons on the rest.
            fixed=total(u for i,u in enumerate(U) if i not in I)
            mask=total(1<<i for i in I)
            free=(t-1)^mask
            for doubles in combinations(I,size//2):
                val=fixed^total(1<<i for i in doubles)
                z=free
                while True:
                    ans.setdefault(val^z,(size,I))
                    if z==0:
                        break
                    z=(z-1)&free
    for y in range(2*t):
        true=states.get((n,y),n+1)
        if y not in ans:
            assert true==n+1
            stats["no"]+=1
            continue
        size,I=ans[y]
        assert size==true
        stats[size]+=1
        a=y^total(U)^total(U[i] for i in I)
        selected=[]
        for i,u in enumerate(U):
            if i in I:
                if a>>i&1:
                    selected.extend((2*i,2*i+1))
            else:
                selected.append(2*i+((a>>i)&1))
        assert len(selected)==n and total(X[i] for i in selected)==y
    return X

def main():
    stats=Counter()
    for u in (0,61):
        X=test([0,u,16,4,8,64],stats)
        sol=[s for s in combinations(range(12),6) if total(X[i] for i in s)==28]
        assert sol==[(4,5,6,7,8,9)]
        print("tight",X,"distinct",len(set(X)),"target",28,"sol",sol)
    rng=Random(6701)
    for i in range(100):
        n=rng.randint(2,9)
        t=1<<n
        U=[0,t]+[rng.randrange(2*t) for _ in range(n-2)]
        rng.shuffle(U)
        test(U,stats)
    print("by minimum defect",dict(stats))

if __name__=="__main__":
    main()
