"""Finite adversarial checks of marked projections and five-point traces."""
from itertools import product,combinations
def masks(n):
    F=(1<<n)-1
    D={}
    for T in range(1,F+1):
        if T==F:
            D[T]=[1<<i for i in range(n)]
        elif T.bit_count()<=2:
            D[T]=[T]
        else:
            runs=T&~(((T<<1)&F)|(T>>(n-1)))
            if runs.bit_count()==1:
                end=T&~((T>>1)|((T&1)<<(n-1)))
                D[T]=[runs|end]
    return D
def verify():
    p=q=0
    for n in range(1,14):
        D=masks(n)
        for T,R in product(D,repeat=2):
            if T&R:
                for s,t in product(D[T],D[R]):
                    p+=1
                    assert s.bit_count()<=2 and t.bit_count()<=2
                    assert T&t or R&s
        for S in combinations(range(n),5):
            Y=sum(1<<i for i in S)
            u=sum(1<<i for i in S[::2])
            for T in D:
                assert T&Y!=u
                q+=1
    print('intersecting pairs with markings',p,'5-point projections',q)
if __name__=='__main__':verify()
