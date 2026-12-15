"""Eight-cycle, integral strict separation up to D symmetries."""
from ultra_check_51_price import price,add
from itertools import combinations,product
from collections import Counter
def pairs(V):
    if not V:
        yield ()
        return
    a=min(V)
    for b in sorted(V-{a}):
        for R in pairs(V-{a,b}):yield ((a,b),)+R
def addQ(data,I,Q):
    n,q,E,X,Y,J,T=data
    M=E.copy()
    T=T.copy()
    a,l=I
    R=[(a+i)%n for i in range(l)]
    P=X
    for x in R:P^=1<<x
    for x in R[:-1]:P|=1<<(q+x)
    L=0
    for u,v in Q:
        # A separate copy is required even when both vertices form an F edge.
        L|=1<<len(M)
        M.append((u,v))
    assert add(T,(P^L)<<1)
    return (n,q,M,X,Y,J+[(P,L)],T)
def basic(n,k):
    q=n+k
    E=[(2*i,2*i+1) for i in range(q)]+[(2*i+1,(2*i+2)%(2*n)) for i in range(n)]
    X=(1<<q)-1;Y=(X^((1<<n)-1))|(((1<<n)-1)<<q)
    return (n,q,E,X,Y,[],{i+1:(2<<i)|int(i==q) for i in range(q+n)})
def gen(n,k,I):
    a,l=I
    return pairs(set(range(2*(n+k)))-{2*a,2*((a+l-1)%n)+1})
from functools import lru_cache
@lru_cache(None)
def orbit(v,k):
    (i,m),Q=v
    R=[]
    for f in (False,True):
        for h in range(4):
            for b in range(1+k):
                def perm(x):
                    if x>=8:return x^b
                    return 2*(((h-x//2) if f else (h+x//2))%4)+((x%2)^int(f))
                im=((h-i-m+1)%4 if f else (i+h)%4,m)
                R.append((im,tuple(sorted(tuple(sorted((perm(a),perm(b)))) for a,b in Q))))
    return tuple(R)
@lru_cache(None)
def canonical(G,k):
    return min(tuple(sorted(t)) for t in zip(*(orbit(v,k) for v in G)))
def audit(k):
    assert k in (0,1)
    D=basic(4,k)
    V={}
    A=[(i,2) for i in range(4)];B=[(i,3) for i in range(4)]
    stats=Counter()
    def instance(L):
        G=D
        for i,Q in L:G=addQ(G,i,Q)
        return G
    @lru_cache(None)
    def okay(T):
        stats[len(T)]+=1
        return bool(price(*instance(T)))
    def good(T):return okay(canonical(T,k))
    for I in A+B:
        V[I]=[(I,Q) for Q in gen(4,k,I) if good(((I,Q),))]
    print(k,'single counts',list(map(len,V.values())),flush=True)
    def extend(prefix,slot):
        out=set()
        for T in prefix:
            for v in V[slot]:
                if all(good((a,v)) for a in T):out.add(T+(v,))
        return out
    patterns=[A,[A[1],A[2],A[3],B[0],B[3]],[A[2],A[3],B[0],B[1],B[3]]]
    for L in patterns:
        T={()}
        for h in L:T=extend(T,h)
        T={canonical(t,k) for t in T}
        print('pair-pass orbits',L,len(T),stats,flush=True)
        for length in range(3,len(L)+1):
            T={t for t in sorted(T) if all(good(sub) for sub in combinations(t,length))}
            print('passes',length,len(T),stats,flush=True)
            if not T:break
        if T:
            t=min(T)
            data=instance(t)
            print('FOUND',t,data,price(*data),flush=True)
            return True
    return False

if __name__=='__main__':
    for k in (0,1):
        if audit(k):break
