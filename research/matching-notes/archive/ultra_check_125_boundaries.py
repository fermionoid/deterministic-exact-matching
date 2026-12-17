"""Integer reference checks for the two local facts, tight cuts and Section 7."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
from ultra_check_125_mixed import params,indices

def matchings(n,E,allow_partial=False):
    inc=[[] for _ in range(n)]
    for j,(u,v) in enumerate(E):
        inc[u].append((v,j));inc[v].append((u,j))
    def rec(S):
        if not S:
            yield 0
            return
        u=(S&-S).bit_length()-1
        if allow_partial:yield from rec(S^(1<<u))
        for v,j in inc[u]:
            if S>>v&1:
                for f in rec(S^(1<<u)^(1<<v)):yield f|1<<j
    return list(rec((1<<n)-1))
def small(n):
    E=list(combinations(range(n),2))
    V=(1<<n)-1
    masks=[(1<<u)|(1<<v) for u,v in E]
    P=matchings(n,E)
    M=matchings(n,E,True)
    # Every support in which all edges occur in PMs is such a union.
    family={0}
    for f in P:family.update([x|f for x in family])
    family.remove(0)
    totals=Counter()
    def delta(S):return sum(1<<j for j,e in enumerate(masks) if e&S and e&~S)
    odd={S:delta(S) for S in range(1,V) if S.bit_count()%2}
    for L in sorted(family):
        PM=[f for f in P if f&~L==0]
        LL,c,b=params(n,E,PM)
        assert L==LL and b>=0
        candidate={f&~L for f in P if f&~L}
        for X in candidate:
            if any(Y!=X and Y&X==Y for Y in candidate):continue
            assert X.bit_count()<=2*c
            totals["minimal"]+=1
        cuts=[(S,D) for S,D in odd.items() if all((D&f).bit_count()==1 for f in PM)]
        totals["tight"]+=len(cuts)
        for f in M:
            if f&~L:continue
            p=n-2*f.bit_count()
            dp={0:0}
            for S,D in cuts:
                e=(D&f).bit_count()-1
                if e<=0:continue
                assert e<=2**b*(1+p)
                for J,x in list(dp.items()):
                    if S&J==0:dp[J|S]=max(dp.get(J|S,0),x+e)
            assert max(dp.values())<=p+b*2**b*(1+p)
            totals["partial"]+=1
    print("all supports",n,len(family),dict(totals))
def ears(c):
    E=[(4*i+a,4*i+b) for i in range(c) for a in (0,1) for b in (2,3)]
    E.extend((4*i+1,4*((i+1)%c)) for i in range(c))
    E.extend((4*i+2,4*i+3) for i in range(c))
    F=matchings(4*c,E)
    assert Counter((f>>(4*c)).bit_count() for f in F)=={0:2**c,2*c:1}
def assignment(n,E,W,order):
    # States by already used right-hand labels. Discard closed columns immediately.
    adj=[[] for _ in range(n)]
    for (u,v),w in zip(E,W):
        adj[u].append((v,w));adj[v].append((u,w))
    last=[None]*n
    for i,u in enumerate(order):
        for v,w in adj[u]:last[v]=i
    close=[0]*n
    for v,i in enumerate(last):close[i]|=1<<v
    dp={0:1}
    for i,u in enumerate(order):
        new={}
        for s,r in dp.items():
            for v,w in adj[u]:
                if s>>v&1:continue
                t=s|1<<v
                if close[i]&~t:continue
                new[t]=new.get(t,0)|(r<<w)
        dp=new
    return set(indices(dp[(1<<n)-1]))
def example(u,L):
    m=4*u+2
    z=2*u+1
    n=m+4*L
    A=list(range(m,m+2*L))
    B=list(range(m+2*L,n))
    circ=[*range(z),*A,z,*B[::-1],*range(z+1,m)]
    pot=[0]*n
    pot[z]=-L
    for T in (A,B):
        for j,v in enumerate(T,1):pot[v]=j//2*(-1 if j%2 else 1)
    E=list(zip(circ,circ[1:]+circ[:1]))
    W=[pot[a]+pot[b] for a,b in E]
    assert set(W)=={0,1} and sum(pot)==L
    E.extend([(0,z)]+[(i,m-i) for i in range(1,2*u+1)])
    W.extend([0]+[1]*(2*u))
    assert len(set(tuple(sorted(e)) for e in E))==len(E)
    # Pair the two sides of the unfolded ring to keep the frontier small.
    order=[0]+[v for i in range(1,n//2) for v in (circ[i],circ[-i])]+[z]
    DD=assignment(n,E,W,order)
    assert sorted(DD)[:2]==[2*L,2*L+2]
    if u<=10:
        F=matchings(n,E)
        by=Counter()
        full=0;low=0
        for f in F:
            w=sum(W[i] for i in indices(f))
            by[w]+=1;full|=f
            if w==L:low|=f
            if w==2*L+2*u:assert f>>n==(1<<(2*u+1))-1
        assert set(by)=={L}|set(range(2*L,2*L+2*u+1,2))
        assert low==(1<<n)-1 and full==(1<<len(E))-1
        assert by[L]==2 and by[2*L+2*u]==1
        return len(F)
    return 0
if __name__=='__main__':
    for n in (2,4,6):small(n)
    for c in range(1,11):ears(c)
    print('sharp ear examples 1..10 OK')
    cnt=0
    for u in range(1,41):
        for L in (2*u+1,2*u+2,3*u+5):cnt+=example(u,L)
    print("Section 7: 120 covers and",cnt,"original PMs in 30 graphs")

