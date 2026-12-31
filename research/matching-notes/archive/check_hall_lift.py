from hall_lift import hall,simple_test
from krylov_frame import packings
from itertools import combinations_with_replacement
from random import Random

def check():
    rng=Random(3264)
    nm=ni=yes=0
    for n in range(1,12):
        for T in combinations_with_replacement(range(n),n):
            if sum(T)%n:continue
            hall(n,T)
            nm+=1
    for n in range(2,10):
        S=[s for s in range(n) if s!=1]
        for mask in range(1<<len(S)):
            B=[s for j,s in enumerate(S) if mask>>j&1]
            T=packings([[(i+s)%n for s in [1]+B] for i in range(n)])
            for omit in [False,True]:
                miss={s:rng.randrange(n) if omit else -1 for s in B}
                A={(i,(i+s)%n) for s in B for i in range(n) if i!=miss[s]}
                for k in range(n):
                    P=simple_test(n,k,A)
                    assert (P is not None)==(k in T)
                    if P is not None:
                        assert len({i for i,j in P})==k
                        assert {i for i,j in P}=={j for i,j in P}
                        assert all((i,j) in A or j==(i+1)%n for i,j in P)
                        yes+=1
                    ni+=1
    print("multisets, decisions, recovered",nm,ni,yes)
if __name__=="__main__":check()
