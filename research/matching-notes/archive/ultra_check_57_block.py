"""Exhaust all barriers and choices on small simple graphs for the one-sided blocker."""
from itertools import combinations,product
from functools import lru_cache
from collections import Counter
def bits(x):
    while x:
        a=x&-x;x-=a;yield a.bit_length()-1
def scan(u,s):
    n=u+s;U=(1<<u)-1;V=(1<<n)-1;X=V^U
    E=[(i,j) for i,j in combinations(range(n),2) if not(i<u and i^1==j)]
    count=Counter()
    for g in range(1<<len(E)):
        adj=[(1<<(i^1) if i<u else 0) for i in range(n)]
        for i in bits(g):
            x,y=E[i]
            adj[x]|=1<<y;adj[y]|=1<<x
        @lru_cache(None)
        def cov(Q):
            if not Q:return 0
            i=next(bits(Q));Q^=1<<i
            return max([cov(Q)]+[2+cov(Q^1<<j) for j in bits(Q&adj[i])])
        h=cov(V)-u
        assert h>=0 and h%2==0
        count['graphs']+=1
        def odd(Y):
            while Y:
                J=1<<next(bits(Y))
                while True:
                    W=J
                    for j in bits(J):W|=adj[j]&Y
                    if W==J:break
                    J=W
                Y^=J
                if J.bit_count()%2:yield J
        for Z in range(1<<n):
            z=Z.bit_count()
            if z+s-h>n-z:continue
            L=list(odd(V^Z))
            if len(L)!=z+s-h:continue
            count['barriers']+=1
            B=[[j if j>=u else j//2 for j in bits(J) if j>=u or Z>>(j^1)&1] for J in L]
            assert all(B)
            touched={j//2 for j in bits(Z&U)}|set(range(u,n))
            for H in product(*B):
                assert len(set(H))==len(H) and set(H)<=touched
                F=touched-set(H)
                assert len(F)<=h
                alive=U
                for j in F:
                    if j<u:alive^=3<<(2*j)
                for a,b in combinations([j for j in H if j>=u],2):
                    Q=alive|1<<a|1<<b
                    assert cov(Q)<Q.bit_count()
                    count['two']+=1
                count['choices']+=1
    print(u,s,sorted(count.items()),flush=True)
if __name__=='__main__':
    for args in [(0,5),(2,4),(4,2)]:scan(*args)

