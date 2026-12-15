"""Signed subsequences. Slots are numbered 0..m-1 here, 1..m in the note."""
from itertools import combinations,permutations
from math import comb

def masks(m,t):
    for S in combinations(range(m),t):
        yield sum(1<<i for i in S)
def order_tests(X,Y,P,N):
    k=0
    for p,v in zip(P,N):
        if (X>>p)&1:
            if k:return False
            k=1
        if (Y>>v)&1:
            if not k:return False
            k=0
    return not k
def pair_ok(X,Y,m,s):
    a=tuple(range(m))
    return order_tests(X,Y,a,a) and order_tests(X,Y,a,[(j-s)%m for j in a])
def halls(X,P,N):
    g=[]
    for p,v in zip(P,N):
        if X>>p&1:g.append(0)
        if g:g[-1]|=1<<v
    return g
def bipartite(X,P,N):
    m=len(P);a=tuple(range(m))
    L=halls(X,a,a);R=halls(X,P,N)
    matched=[-1]*len(R)
    def aug(i,seen):
        for j,T in enumerate(R):
            if j not in seen and T&L[i]:
                seen.add(j)
                if matched[j]<0 or aug(matched[j],seen):
                    matched[j]=i;return True
        return False
    return all(aug(i,set()) for i in range(len(L)))
def candidates(X,m,s):
    # Returns feasible (wrap count, witness Y) from the interval equations.
    t=X.bit_count()
    def F(i):
        b,r=divmod(i,m)
        return b*t+(X&((1<<r)-1)).bit_count()
    lo=max(F(i+s+1)-F(i)-1 for i in range(m))
    hi=min(F(i+s)-F(i+1)+1 for i in range(m))
    for u in range(max(lo,-F(-s)),min(hi,F(s))+1):
        def G(i):return min(F(i),F(i+s)-u)
        Y=sum((G(i+1)-G(i))<<i for i in range(m))
        assert pair_ok(X,Y,m,s)
        assert (Y>>(m-s)).bit_count()==u
        yield u,Y
def window_tests():
    n=0
    for m in range(2,9):
        for s in range(1,m):
            for t in range(m+1):
                T=list(masks(m,t))
                for X in T:
                    a={u for u,Y in candidates(X,m,s)}
                    b={(Y>>(m-s)).bit_count() for Y in T if pair_ok(X,Y,m,s)}
                    assert a==b
                    n+=1
    print("raw shifts X",n)
def families(p,r,q):
    t=r*q;L=p*r;m=L*q
    assert p>=3 and r>=2 and q>=2
    R=sum(1<<(p*i) for i in range(t))
    first2=3
    piv=sum(1<<(L*i) for i in range(q))
    for s in [L-1,L+1]:
        base=list(candidates(R,m,s))
        near=R|2 if s==L-1 else R^1
        assert list(candidates(near,m,s))
        assert base
        for tail in combinations(range(2,L),r-2):
            X=(first2+sum(1<<i for i in tail))*piv
            Y=X if s==L-1 else (X>>1)|(1<<(m-1))
            assert pair_ok(X,Y,m,s)
        if m<=24:
            A=tuple(range(m))
            B=tuple((j-s)%m for j in A)
            anchor=((1<<r)-1)*piv
            for j in [t,t+(1 if s==L-1 else -1)]:
                H=[X for X in masks(m,j) if bipartite(X,A,B)]
                assert (anchor in H)==(j==t)
                d=min(((X&~anchor) if s==L-1 else (anchor&~X)).bit_count() for X in H if X!=anchor)
                bound=q if s==L-1 else (q+1)//2
                assert d>=bound
                print('m,s,t,layer,size,min,bound',m,s,t,j,len(H),d,bound)
    print('family',p,r,q,'isolated at least',comb(L-2,r-2))
def exchange():
    # Return the first ordinary exchange failure, checked by direct Y enumeration.
    for m in range(1,7):
        A=tuple(range(m))
        for t in range(2,m-1):
            T=list(masks(m,t))
            D={x:[y for y in T if order_tests(x,y,A,A)]for x in T}
            for P in permutations(A):
                for N in permutations(A):
                    H={x for x in T if any(order_tests(x,y,P,N)for y in D[x])}
                    for x in sorted(H):
                        for z in sorted(H):
                            for e in range(m):
                                if (x & ~z & (1<<e)) and all((x^(1<<e)^(1<<f)) not in H for f in range(m) if z&~x&(1<<f)):
                                    print('exchange',m,t,P,N,sorted(H),x,z,e)
                                    return
if __name__=='__main__':
    window_tests()
    exchange()
    for args in [(3,2,2),(4,2,2),(4,2,3),(4,3,2),(4,6,6)]:families(*args)

