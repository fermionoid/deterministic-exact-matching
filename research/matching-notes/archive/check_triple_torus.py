"""Compare winding predictions with the direct three-point predicate."""
from itertools import permutations,combinations
from random import Random
from math import gcd
def check(a):
    n=len(a);m=n//2
    def legal(t):
        x,y,z=sorted(a[i] for i in t)
        return (y-x)&(z-y)&(n+x-z)&1
    c=0;good=0
    for i in range(n):
        for l in range(1,n-1,2):
            c+=legal((i,(i+1)%n,(i+1+l)%n))
    if c==0:
        good=any(legal((i,(i+3)%n,(i+3+l)%n)) for i in range(n) for l in range(1,n-3,2))
        assert good==(n>=7)
    H=[((a[(i+1)%n]-a[i])*(m+1)+m)%n-m for i in range(n)]
    assert sum(H)%n==0
    z=sum(H)//n
    assert sum(abs(h-z) for h in H)<=4*c
    assert (c==0)==(len(set(H))==1 and any(2*j*abs(H[0])==n+(-1)**(j+1) for j in range(2,m+1)))
    return int(c==0)
if __name__=='__main__':
    from collections import Counter
    rng=Random(234)
    for n in [5,7,9]:
        print(n,Counter(check((0,)+p) for p in permutations(range(1,n))))
    print("all generators",Counter(check([s*j%n for j in range(n)]) for n in range(5,102,2) for s in range(1,n) if gcd(n,s)==1))
    print("random",Counter(check(rng.sample(range(n),n)) for n in range(11,62,2) for _ in range(40)))
