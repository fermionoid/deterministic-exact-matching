from cycle_cone import *
from itertools import combinations,product
from functools import lru_cache
from random import Random
def feasible(E,F):
    U=sorted(z for i in F for z in E[i])
    return len(set(U))==len(U) and all((a+b)%2 for a,b in zip(U,U[1:]+U[:1]))
def groups(E):
    return [p for p in product(range(2),repeat=len(E))
            if any(p) and feasible(E,[i for i,z in enumerate(p) if z])]
def oracle(E):
    arr=groups(E)
    @lru_cache(None)
    def search(x):
        if not any(x):return True
        first=next(i for i,z in enumerate(x) if z)
        for p in arr:
            if p[first] and all(a>=b for a,b in zip(x,p)) and search(tuple(a-b for a,b in zip(x,p))):return True
        return False
    return search,arr
def check(n,E,X,ans):
    R=decompose(n,E,X)
    assert (R is not None)==ans,(n,E,X,ans,R)
    if ans:
        assert all(k>0 and F and feasible(E,F) for k,F in R)
        assert all(x==sum(k for k,F in R if i in F) for i,x in enumerate(X))
        return len(R)
    return 0
if __name__=='__main__':
    total=yes=large=largest=0
    rng=Random(43671)
    for n in [2,4,6,8,10]:
        for _ in range(28):
            E=rng.choices(list(combinations(range(n),2)),k=rng.randint(3,8))
            search,G=oracle(E)
            for _ in range(12):
                X=tuple(rng.randrange(3) for e in E)
                test=search(X)
                yes+=int(test);total+=1
                check(n,E,X,test)
            if G:
                W=[rng.getrandbits(210) for _ in G]
                X=[sum(w*p[i] for w,p in zip(W,G)) for i in range(len(E))]
                large+=1;largest=max(largest,check(n,E,X,True))
    print(total,yes,large,largest)
