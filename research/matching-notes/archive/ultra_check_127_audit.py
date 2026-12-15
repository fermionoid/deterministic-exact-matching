"""Independent ordered reversal and physical matching enumeration.
L_i=2*i, R_i=2*i+1. A tuple (x,y,P) records ordered holes and all mates (-1 at holes).
"""
from itertools import product,combinations
from collections import defaultdict
from random import Random
def side(u):return (u^(u>>1))&1
def E(a,b):return (a,b) if a<b else (b,a)
class Graph:
    def __init__(self,d,r,chords):
        n=2*d
        self.d,self.r,self.n=d,r,n
        self.h=tuple((v+(-1 if v%2==0 else 1))%n for v in range(n))
        self.red=[set([a]) for a in self.h]
        self.chords=set()
        for a,b in chords:
            assert 0<=a<n and 0<=b<n and side(a)==side(b) and a!=b and a not in self.red[b]
            self.chords.add(E(a,b));self.red[a].add(b);self.red[b].add(a)
    def roots(self):
        d,r,h=self.d,self.r,self.h
        for i in range(d):
            M=[a^1 for a in range(2*d)]
            x=2*i;y=(x+2*r-3)%(2*d)
            for k in range(r-2):
                a=(x+2*k+1)%(2*d)
                b=h[a];M[a]=b;M[b]=a
            M[x]=M[y]=-1
            yield x,y,tuple(M)
            yield y,x,tuple(M)
    def count(self,P):return sum(P[a]==b for a,b in self.chords)
    def success(self,T):
        x,y,P=T
        return any(P[a]==a^1 and (a^1) in self.red[y] for a in self.red[x])
    def forward(self,T):
        u,v,P=T;h=self.h;a=h[u];b=P[a];M=list(P)
        if b!=a^1:
            assert b>=0 and b!=u
            M[a]=u;M[u]=a;M[b]=-1
            return b,v,tuple(M)
        if v==u^1:
            M[u]=v;M[v]=u;M[a]=M[b]=-1
            return b,a,tuple(M)
        j=v^1;y=P[j]
        M[u]=a;M[a]=u;M[b]=M[y]=-1;M[v]=j;M[j]=v
        return b,y,tuple(M)
    def rev(self,T,forest=False):
        x,y,P=T;h=self.h
        for a in sorted(self.red[x]-{h[x]}):
            if P[a]==h[a]:
                u=h[a];M=list(P)
                M[x]=a;M[a]=x;M[u]=-1
                yield u,y,tuple(M)
        a=x^1;u=h[a]
        if a==y:
            v=u^1
            if P[u]==v:
                M=list(P);M[x]=a;M[a]=x;M[u]=M[v]=-1
                if not forest or self.count(M):yield u,v,tuple(M)
        elif P[a]==u:
            for j in sorted(self.red[y]):
                v=j^1
                if P[j]==v:
                    M=list(P);M[x]=a;M[a]=x;M[u]=M[v]=-1;M[j]=y;M[y]=j
                    if not forest or self.count(M):yield u,v,tuple(M)
    def matchings(self,holes,red):
        P=[-1]*self.n
        def visit(U,h,c):
            if h<0 or c<0 or len(U)<h+2*c:return
            if not U:
                if not h and not c:yield tuple(P)
                return
            i=min(U)
            A=U-{i}
            if h:yield from visit(A,h-1,c)
            for j in (self.red[i]|{i^1})&A:
                P[i]=j;P[j]=i
                yield from visit(A-{j},h,c-(j!=i^1))
                P[i]=P[j]=-1
        yield from visit(set(range(self.n)),holes,red)
    def states(self):
        for P in self.matchings(2,self.r-2):
            x,y=[v for v,j in enumerate(P) if j<0]
            yield x,y,P
            yield y,x,P
    def check(self):
        states=set(self.states());d=self.d;F=set();rev=defaultdict(set)
        roots=set(self.roots())
        assert len(roots)==2*d and roots=={t for t in states if self.count(t[2])==0}
        targets=set(self.matchings(0,self.r))
        for t in states:
            x,y,P=t;z=self.forward(t)
            assert z in states and side(x)!=side(y)
            rev[z].add(t)
            q=self.count(P)
            assert q-self.count(z[2]) in (0,1)
            assert sum(v!=w for v,w in zip(P,z[2]))<=6
            if self.success(t):F.add(t)
        assert bool(targets)==bool(F)
        for t in states:
            L=list(self.rev(t))
            assert set(L)==rev[t] and len(L)==len(rev[t])
        dist={t:0 for t in roots};Q=list(roots)
        for t in Q:
            for w in self.rev(t,True):
                assert w not in dist
                dist[w]=dist[t]+1;Q.append(w)
        assert set(Q)==states
        assert all(dist[t]<=self.count(t[2])*d for t in states)
        for t in roots:
            z=t;seen=set()
            for i in range(d):
                seen.add(z[2]);z=self.forward(z)
            assert len(seen)==d and z==t
        return len(states),len(targets)
    def search(self,mode=0,full=False):
        roots=list(self.roots())
        Q=roots[:];seen={x[:2]:x for x in Q};pred={x:None for x in Q}
        paths=[]
        for t in Q:
            if self.success(t):
                paths.append(t)
                if not full:return t
            L=list(self.rev(t,True))
            if mode==1:L.sort()
            if mode==2:L.sort(reverse=True)
            if mode==3:L.reverse()
            for v in L:
                if v[:2] not in seen:
                    seen[v[:2]]=v;Q.append(v);pred[v]=t
        if full:return seen,pred,paths
        return None
def short(d,rng,p=.8):
    out=[]
    for parity in (0,1):
        A=list(range(2*parity+1,2*d,4))
        rng.shuffle(A)
        while len(A)>=2:
            a=A.pop();b=A.pop()
            if rng.random()<p:
                out.append(E((a+rng.randrange(2))%(2*d),(b+rng.randrange(2))%(2*d)))
    return sorted(out)
def audit():
    rng=Random(127);n=s=t=0
    for d in range(2,13,2):
        A=[(i,j) for i,j in combinations(range(2*d),2) if side(i)==side(j) and j-i not in (1,2*d-1)]
        samples=[[],A] if d<=6 else [[]]
        if d==4:samples=[[a for a,b in zip(A,I) if b] for I in product((0,1),repeat=len(A))]
        else:
            samples.extend(short(d,rng) for _ in range(12))
            samples.extend(rng.sample(A,min(len(A),d//2+2)) for _ in range(8))
        for ch in samples:
            for r in range(2,d+1,2):
                S,T=Graph(d,r,ch).check()
                n+=1;s+=S;t+=T
        print("through",d,n,s,t,flush=True)
if __name__=='__main__':audit()

