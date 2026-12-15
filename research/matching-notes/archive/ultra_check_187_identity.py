"""Direct physical enumeration including parallel red chords. No main imports."""
from itertools import product
from collections import defaultdict

def graphs(W):
    if not W:yield ();return
    yield from graphs(W[1:])
    for j in range(1,len(W)):
        for e in graphs(W[1:j]+W[j+1:]):yield ((W[0],W[j]),)+e

def audit(n,D):
    N=2*n+1;m=len(D)
    byhole=defaultdict(list)
    inc=[[] for _ in range(N)]
    for j in range(2*n):
        inc[j].append((j+1,int(j%2==0),0))
    for h,(v,u) in enumerate(D):inc[v].append((u,1,1<<h))
    def enumerate_pm(mask,t,X):
        if not mask:yield t,X;return
        x=(mask&-mask).bit_length()-1
        for y,c,a in inc[x]:
            if mask>>y&1:yield from enumerate_pm(mask^(1<<x)^(1<<y),t+c,X|a)
    for x in range(N):
        for t,X in enumerate_pm(((1<<N)-1)^(1<<x),0,0):byhole[x,t,X.bit_count()].append(X)
    def P(x,t,k,s):
        return sum((-1)**((s&X).bit_count()%2) for X in byhole.get((x,t,k),()))
    checked=optional=0
    for v,t,k in product(range(N),range(n+1),range(m+1)):
        if not k:
            assert P(v,t,k,0)==(v==2*t);continue
        if k>t:assert not byhole[v,t,k];continue
        for direction in (1,-1):
            i=v+direction
            if not 0<=i<N:continue
            u=i+direction; f=0<=u<N
            T=t+int(min(i,v)%2==0);tb=T-int(min(i,u)%2==0)
            d=next((j for j,p in enumerate(D) if i in p),None)
            Aset=byhole[v,t,k]
            Bset=byhole[u,tb,k] if f else []
            if d is not None:
                y=sum(D[d])-i
                cut=min(i,u)
                H=sum(1<<p for p,(r,s) in enumerate(D) if r<=cut<s) if f else 0
                b=(cut+1-int(y<=cut))%2 if f else 0
                ed=any(X>>d&1 for X in Aset)
                fd=any(X>>d&1 for X in Bset)
                ef=any(not(X>>d&1) for X in Aset)
            for s in range(1<<m):
                A=P(v,t,k,s); B=P(u,tb,k,s) if f else 0
                checked+=1
                if d is None:assert A==B;continue
                sign=(-1)**(s>>d&1)
                assert A==B+sign*((-1)**b)*P(y,T-1,k-1,s^H)
                C=sign*P(y,T-1,k-1,s)
                if not fd:assert A==B+C;optional+=1
                if not ed:assert A==B-C;optional+=1
                if not ef:assert A==-B+C;optional+=1
    return checked,optional
if __name__=='__main__':
    for n in range(4):
        stats=[audit(n,D) for D in graphs(tuple(range(2*n+1)))]
        print(n,len(stats),tuple(map(sum,zip(*stats))))

