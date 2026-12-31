"""Exact checks for the affine example, plus the two Pfaffian obstructions."""
from math import comb,prod
from functools import lru_cache
from itertools import combinations
from collections import Counter


def affine():
    n=12
    E={}
    for i in range(n):
        h,r=divmod(i,3)
        for j in range(n):
            g,c=divmod(j,3)
            if g==(h+1)%4:E[i,j]=1
            if g==h and (r,c)!=(1,0):
                E[i,j]=int((r,c)==(1,1) or (h>=2 and c==2 and r!=1))
    adj=[sum(1<<j for j in range(n) if (i,j) in E) for i in range(n)]
    for X in range(1,1<<n):
        N=0
        for i in range(n):
            if X>>i&1:N|=adj[i]
        assert N.bit_count()>=min(n,X.bit_count()+2)
    @lru_cache(None)
    def count(mask):
        if not mask:return 1
        i=n-mask.bit_count()
        return sum(count(mask^1<<j) for j in range(n) if mask>>j&1 and (i,j) in E)
    U=(1<<n)-1
    assert count(U)==105504
    def target(mask,left,prefix):
        if not mask:
            if not left:yield prefix
            return
        i=len(prefix)
        for j in range(n):
            if mask>>j&1 and (i,j) in E and E[i,j]<=left:
                yield from target(mask^1<<j,left-E[i,j],prefix+(j,))
    P=list(target(U,2,()))
    assert len(P)==48
    def coeff(values):
        total=[0]*67
        for p in P:
            a=[(-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2))]
            for i,j in enumerate(p):
                b=[comb(j,h)*values[i]**(j-h) for h in range(j+1)]
                c=[0]*(len(a)+len(b)-1)
                for s,x in enumerate(a):
                    for t,y in enumerate(b):c[s+t]+=x*y
                a=c
            total=[x+y for x,y in zip(total,a)]
        return total
    assert not any(coeff(range(n)))
    print('affine edges, red, total, target',len(E),sum(E.values()),count(U),len(P))
    for V in ([1,0]+list(range(2,n)),[i*i for i in range(n)],[2**i for i in range(n)]):
        B=coeff(V)
        print('first nonzero term',next((j,y) for j,y in enumerate(B) if y))
        assert any(B)


def pf(n,R,B,power):
    free=sorted(set(range(n))-set(sum(R,())))
    E=R+B+list(zip(free[::2],free[1::2]))
    assert len({tuple(sorted(x)) for x in E})==len(E)
    red={0,len(R)}
    def visit(U):
        if not U:
            yield ()
            return
        v=min(U)
        for i,(a,b) in enumerate(E):
            if v in (a,b) and a in U and b in U:
                for y in visit(U-{a,b}):yield (i,)+y
    pm=list(visit(set(range(n))))
    assert len(pm)==2
    data=[]
    for X in pm:
        assert len(set(X)&red)==1
        C=[E[i] for i in X]
        assert all(x<y for x,y in C)
        sg=sum(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(C,2))
        data.append((sg,sum(x**power for x,y in C),sorted(y**power-x**power for x,y in C)))
    assert data[0][1:]==data[1][1:] and sum(x[0] for x in data)%2
    print('pf n,power',n,power,'edges',E,'red',sorted(red),'pm',pm,'data',data)


if __name__=='__main__':
    affine()
    pf(8,[(0,1),(2,4),(3,6)],[(0,3),(1,2),(4,6)],1)
    pf(20,[(1,11),(4,16),(7,8),(13,19)],[(1,4),(7,13),(8,16),(11,19)],2)


def joint():
    U=set(range(20))
    A=[(0,3),(6,12),(9,18),(0,9),(3,6),(12,18)]
    B=[(1,11),(4,16),(7,8),(13,19),(1,4),(7,13),(8,16),(11,19)]
    blue=set(A+B+[(10,14),(15,17)])
    red=set(combinations(range(20),2))-blue
    assert not ({2,5}&set(sum(blue,())))
    def visit(U):
        if not U:
            yield ()
            return
        v=min(U)
        for w in sorted(U-{v}):
            if (v,w) in blue:
                for rest in visit(U-{v,w}):yield ((v,w),)+rest
    P=[((2,5),)+R for R in visit(U-{2,5})]
    assert len(P)==4
    assert len(red)==174
    print('joint complete K20, target 1, blue',sorted(blue))
    for h in [1,2]:
        s=Counter()
        for R in P:
            f=sum(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(R,2))
            key=sum(i**h for i,j in R),tuple(sorted(j**h-i**h for i,j in R))
            s[key]+=(-1)**f
        assert all(not v for v in s.values())
        print('exponent power, denominator classes, signed counts',h,len(s),list(s.values()))


if __name__=='__main__':joint()


def family(t):
    # On the full graph of size 1620*t, verify the two untouched component
    # identities and exhibit matchings with 0, t, t+1 red edges.
    V=set(range(1620*t))
    blue=set()
    A0=[(20,21),(22,24),(23,26)]
    A1=[(20,23),(21,22),(24,26)]
    B0=[(1,11),(4,16),(7,8),(13,19)]
    B1=[(1,4),(7,13),(8,16),(11,19)]
    base=[]
    for s in range(60*t,62*t+1):
        for R,T,p in [(A0,A1,1),(B0,B1,2)]:
            r=[(s*i,s*j) for i,j in R];w=[(s*i,s*j) for i,j in T]
            S=set(sum(r,()))
            assert S<=V and S==set(sum(w,())) and len(S)==2*len(r)
            V-=S
            blue.update(r+w);base+=r
            def expr(Q):
                return sum(i**p for i,j in Q),sorted(j**p-i**p for i,j in Q)
            def sgn(Q):
                return sum(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(Q,2))%2
            assert expr(r)==expr(w) and sgn(r)!=sgn(w)
    v=sorted(V)
    tail=list(zip(v[::2],v[1::2]))
    blue.update(tail)
    for h in [0,t,t+1]:
        if h==1:
            s=60*t
            M=[(20*s,24*s),(21*s,22*s),(23*s,26*s)]+base[3:]+tail
        elif h>=2:
            M=base+tail[h:]+[(tail[j][0],tail[(j+1)%h][1]) for j in range(h)]
        else:M=base+tail
        assert len(M)==810*t and len({u for e in M for u in e})==1620*t
        assert sum(tuple(sorted(e)) not in blue for e in M)==h
    print('joint family checked t',t)


if __name__=='__main__':
    for t in (1,2,3,9,30):family(t)
