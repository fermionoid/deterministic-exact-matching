"""All simple graphs on six labelled vertices with M=01,23,45. No symbolic packages."""
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
M=(3,12,48)
V=63
def bits(x):
    while x:
        a=x&-x;yield a;x^=a
def sub(x):
    allmask=x
    while True:
        yield x
        if not x:return
        x=(x-1)&allmask
def mq(v):return ((v&21)<<1)|((v&42)>>1)
def groups(x):return [m for m in M if x&m]
def fixed(F):return sum(F)
E=[a|b for a,b in combinations(bits(V),2) if a|b not in M]
def components(P,G):
    while P:
        H=P&-P
        while True:
            D=H
            for e in G:
                if e&H:D|=e&P
            if H==D:break
            H=D
        yield H
        P^=H
@lru_cache(None)
def minors(X,Y):
    """Odd coefficients are independent of the characteristic."""
    out=Counter()
    for p in permutations(bits(Y)):
        Q=[]
        for i,j in zip(bits(X),p):
            if i==j:break
            Q.append(i|j)
        else:
            sign=sum(u>v for u,v in combinations(p,2))+sum(i>j for i,j in zip(bits(X),p))
            out[tuple(sorted(Q))]+=(-1)**sign
    basis=tuple(frozenset(P) for P,c in out.items() if abs(c)==1)
    assert all(not c or any(S<=frozenset(P) for S in basis) for P,c in out.items())
    return basis
def cross(L,R,U,G):
    # Retain only U matching edges, not T even if it crosses L,R.
    best=0
    for A in sub(L):
        k=A.bit_count()
        if k<=best:continue
        if any(any(T<=G for T in minors(A|U,B|U)) for B in sub(R) if B.bit_count()==k):best=k
    return best
def minmax(L,R,U,G):
    best=99;W=U|R
    for P in sub(L|U):
        Z=0
        for e in G:
            if P&e:Z|=e&W&~P
        H=[J for J in components(P,G) if not J&L and J.bit_count()%2]
        v=(L&~P).bit_count()+Z.bit_count()-len(H)
        if v<best:best=v;out=P,Z,H
    assert best>=0
    return best,out
def path(L,R,U,G):
    def visit(a,U):
        for e in G:
            if not a&e:continue
            z=e^a
            if z&R:return True
            if z&U and visit(mq(z),U&~(z|mq(z))):return True
        return False
    return any(visit(i,U) for i in bits(L))
def audit(L,R,U,N):
    G=N|set(groups(U))
    r=cross(L,R,U,G)
    v,(P,Z,H)=minmax(L,R,U,G)
    assert v==r
    Z0=0
    for J in H:
        X=mq(J)&Z&U
        assert X
        Z0|=X&-X
    C=groups((L&~P)|(Z&~Z0))
    assert len(C)<=r
    F=fixed(C)
    assert not path(L&~F,R&~F,U&~F,G)
    # Minimum cut by independently testing each possible set of fixed pairs.
    c=None
    pool=groups(L|R|U)
    for i in range(len(pool)+1):
        if any(not path(L&~D,R&~D,U&~D,G) for D in map(fixed,combinations(pool,i))):
            c=i;break
    assert c<=r<=2*c
    return r,c
def cycles(N):
    # All minimal supports where there is a second PM
    G=N|set(M)
    @lru_cache(None)
    def pm(v):
        if not v:return 1
        p=v&-v
        return sum(pm(v^e) for e in G if e&p and e&v==e)
    C=[s for s in sub(V) if mq(s)==s and pm(s)>1]
    # Distinct nonempty disjoint supports contain disjoint cycles.
    nu=2 if any(not x&y for x,y in combinations(C,2)) else int(bool(C))
    T=[s for s in sub(V) if mq(s)==s and pm(V^s)==1]
    t=min(s.bit_count()//2 for s in T)
    return nu,t,[s for s in T if s.bit_count()==2*t]
def run():
    counts=Counter();cuts=Counter();fails=Counter()
    for m in range(1<<len(E)):
        N={e for i,e in enumerate(E) if m>>i&1}
        nu,t,Ts=cycles(N)
        counts[nu,t]+=1
        for T in Ts:
            U=V^T
            for L in sub(T):
                if not L:continue
                for R in sub(T^L):
                    if not R:continue
                    r,c=audit(L,R,U,N)
                    cuts[r,c]+=1
                    if t==2 and nu==1 and R==T^L and L.bit_count()==2:
                        if mq(L)==L:assert r>=1
                        else:
                            assert mq(L)==R
                            if r<2:fails['split']+=1
                    if t==2 and nu==1 and L.bit_count()==R.bit_count()==1 and mq(L)!=R and r==0:
                        fails['single']+=1
    print('graphs',sorted(counts.items()),sum(counts.values()))
    print('cuts (r,c)',sorted(cuts.items()),sum(cuts.values()))
    print('failed stronger claims',sorted(fails.items()))
def edge(x,y):return (1<<x)|(1<<y)
def examples():
    for es,L,R,expected in [
      ([(i,j) for i in (0,2,4) for j in (1,3,5) if i^j!=1],1,4,(0,0)),
      ([(0,2),(1,3),(0,4),(2,4),(1,5),(3,5)],5,10,(1,1)),
      ([(0,2),(1,3),(0,4),(2,4),(1,5),(3,5)],3,12,(2,1))]:
        N={edge(i,j) for i,j in es}
        nu,t,Ts=cycles(N)
        assert (nu,t)==(1,2) and 15 in Ts
        result=audit(L,R,48,N)
        assert result==expected,(result,N)
        print('example',es,L,R,result)
    for k in range(1,51):
        P=[[(i,i+1) for i in range(0,4*k,2)],
           [(i,4*k-1-i) for i in range(2*k)],
           [(i,2*k+i) for i in range(2*k)]]
        for a,b in product(P,repeat=2):
            assert len(list(components((1<<(4*k))-1,[edge(i,j) for i,j in a+b])))>=k
    print('order patterns for k=1..50 OK')
if __name__=='__main__':
    examples();run()

