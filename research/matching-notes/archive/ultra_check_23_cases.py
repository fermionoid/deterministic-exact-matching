"""Independent enumeration and round-by-round tests against the submitted implementation."""
from collections import Counter
from itertools import combinations, product
from random import Random
import sys
from parity_merge import Merge


def twos(n):return [(x,y) for x in range(n) for y in range(x+1,n)]
def pair(a,b):return (1<<a)|(1<<b)
def count(m):return bin(m).count('1')
def members(m):return [i for i in range(m.bit_length()) if m>>i&1]


class Check:
    def __init__(self,n,E):
        self.n=n
        self.full=(1<<n)-1
        self.E=E
        self.M=len(E)
        self.adj=[[] for _ in range(n)]
        for e,(x,y,c,p) in enumerate(E):
            self.adj[x].append((e,y));self.adj[y].append((e,x))
        self.cache={}
        self.H=[0]+[pair(a,b) for a,b in twos(n)]
        self.all={h:list(self.generate(h)) for h in self.H}
        self.base={h:min(L,key=self.key) if L else None for h,L in self.all.items()}
        self.x=self.base[0]
        self.y=None
        self.truth={}
        if self.x is not None:
            for p in [0,1]:
                best=min((v for v in self.all[0] if self.label(v)==p),key=self.key,default=None)
                if best is not None:self.truth[p]=(self.key(best)[0],tuple(members(best)))
                if p!=self.label(self.x):self.y=best

    def generate(self,used):
        if used==self.full:
            yield 0
            return
        i=0
        while used>>i&1:i+=1
        for e,y in self.adj[i]:
            if not used>>y&1:
                for z in self.generate(used|pair(i,y)):yield z|1<<e

    def details(self,z):
        if z not in self.cache:
            idx=members(z)
            used=0
            for e in idx:used|=pair(*self.E[e][:2])
            self.cache[z]=((sum(self.E[e][2] for e in idx),z),sum(self.E[e][3] for e in idx)%2,used)
        return self.cache[z]

    def key(self,z):return self.details(z)[0]
    def label(self,z):return self.details(z)[1]
    def support(self,z):return self.details(z)[2]

    def interval_audit(self):
        if self.y is None:return None
        X=self.x;Y=self.y
        def mate(F):
            tab={}
            for e in members(F):
                x,y=self.E[e][:2]
                tab[x]=(y,e);tab[y]=(x,e)
            return tab
        T,U=mate(X),mate(Y)
        start=next(i for i in range(self.n) if T[i]!=U[i])
        a=[];b=[];xe=[];ye=[];i=start
        while True:
            a.append(i)
            j,x=T[i];b.append(j);xe.append(x)
            i,y=U[j];ye.append(y)
            if i==start:break
        n=len(a)
        assert count(X^Y)==2*n
        P={};Q=set();direct=set()
        for i in range(n):
            z=X
            for l in range(1,n+1):
                j=(i+l-1)%n
                z^=1<<xe[j]
                if l>1:z^=1<<ye[j-1]
                h=pair(a[i],b[j])
                assert z in self.all[h]
                P[i,l]=(z,h)
                if z==self.base[h]:direct.add((i,l))
                if z==min((r for r in self.all[h] if self.label(r)==self.label(z)),key=self.key):Q.add((i,l))
            assert (i,1) in direct and (i,n) in Q
        failures=[]
        for i,l in sorted(Q):
            for r in range(1,n-l):
                if ((i+l)%n,r) not in Q or (i,l+r) in Q:continue
                h=(i+l-1)%n
                z,holes=P[i,l+r]
                lower=[m for m in self.all[holes] if self.label(m)==self.label(z) and self.key(m)<self.key(z)]
                assert lower
                size=min(count(z&~d) for d in lower)
                sites=[]
                for d in lower:
                    if count(z&~d)>2:continue
                    assert count(z&~d)==count(d&~z)==2
                    assert z&~d & (1<<ye[h])
                    q=xe.index(next(e for e in members(z&~d) if e!=ye[h]))
                    assert q not in [(i+t)%n for t in range(l+r)]
                    added={pair(*self.E[e][:2]) for e in members(d&~z)}
                    assert added=={pair(a[(h+1)%n],a[q]),pair(b[h],b[q])}
                    sites.append(q)
                failures.append((i,l,r,h,size,tuple(sites)))
        reachable={(i,1) for i in range(n)}
        for l in range(2,n+1):
            for i in range(n):
                if (i,l) in Q and any((i,j) in reachable and ((i+j)%n,l-j) in reachable for j in range(1,l)):
                    reachable.add((i,l))
        roots=[i for i in range(n) if (i,n) in reachable]
        blocked=[]
        for k in range(3,n+1):
            for starts in combinations(range(n),k):
                ls=[(starts[(i+1)%k]-s)%n for i,s in enumerate(starts)]
                if not all((s,l) in Q for s,l in zip(starts,ls)):continue
                if all((s,ls[i]+ls[(i+1)%k]) not in Q for i,s in enumerate(starts)):
                    blocked.append(starts)
        if all(f[4]<=2 for f in failures):
            assert not blocked and roots
        return n,failures,roots,blocked

    def comps(self,R):
        # Partition by transitive closure on endpoints, independently of Merge.components.
        todo=set(members(R))
        while todo:
            seed=todo.pop()
            C={seed}
            reached=set(self.E[seed][:2])
            while True:
                more={f for f in todo if reached.intersection(self.E[f][:2])}
                if not more:break
                C.update(more)
                todo.difference_update(more)
                for f in more:reached.update(self.E[f][:2])
            yield sum(1<<f for f in C)

    def reference(self,skip_common=False):
        if self.x is None:return {}
        D={(h,self.label(z)):z for h,z in self.base.items() if h and z is not None}
        for t in range(self.n):
            now=D.copy()
            tried=set()
            def offer(z):
                if z in tried:return
                tried.add(z)
                h=self.full^self.support(z)
                if count(h)!=2 or count(z)*2+2!=self.n:return
                assert z in self.all[h]
                k=h,self.label(z)
                if k not in now or self.key(z)<self.key(now[k]):now[k]=z
            for ((u,_),r),((v,_),s) in combinations(D.items(),2):
                if skip_common and u&v:continue
                if not self.support(r^self.x)&self.support(s^self.x):
                    z=r^s^self.x
                    for e in range(self.M):
                        if pair(*self.E[e][:2])&self.support(z)==0:
                            offer(z|1<<e)
                else:
                    for c in self.comps(r^s):
                        offer(r^c)
                        offer(s^c)
            if D==now:break
            D=now
        return D

    def implementation(self,nx=True,trace=False):
        g=Merge(self.n,self.E)
        result={}
        if trace:
            def capture(frame,event,arg):
                if event=='return' and frame.f_code is Merge.solve.__code__:
                    for (h,t),(v,z) in frame.f_locals.get('D',{}).items():
                        assert z in self.all[h] and self.label(z)==t
                        assert v==self.key(z)[0]*(1<<self.M)+z
                        result[h,t]=z
                return capture if frame.f_code is Merge.solve.__code__ else None
            sys.settrace(capture)
        try:got=g.solve(None if nx else self.base.__getitem__)
        finally:
            if trace:sys.settrace(None)
        assert got==self.truth,(self.E,got,self.truth)
        if nx:
            for h in self.H:
                assert g.minimum(h)==self.base[h]
        return result


def crossing():
    # n=3, both equality cases for i=0,j=1.
    return Check(8,[(0,1,0,0),(2,3,0,0),(4,5,0,0),(6,7,0,0),
                    (1,2,3,0),(3,4,3,0),(5,0,3,1),
                    (6,2,0,1),(6,3,0,0),(1,7,0,0),(4,7,0,1),(4,0,1,0),(1,5,1,0)])


def tests():
    cross=crossing()
    print('cross pair',cross.truth,cross.interval_audit())
    print('all PMs',[(members(z),cross.key(z)[0],cross.label(z)) for z in cross.all[0]])
    for L in [[2,3,4],[7,10,12],[0,3,5],[8,9,11]]:
        z=sum(1<<e for e in L)
        assert z in cross.all[cross.full^cross.support(z)]
        print('test',L,'holes',members(cross.full^cross.support(z)),cross.key(z)[0],cross.label(z))
    cross.implementation()
    for n,E in [(0,[]),(1,[]),(2,[(0,1,-(1<<900),j%2) for j in range(4)]),
                (4,[(2,3,3,0),(0,1,-5,0)]),(4,[(0,1,7,1)]),
                (6,[(x,y,(-1)**(x+y)*(1<<500),int(x%2==0)) for x,y in twos(6)])]:
        H=Check(n,E)
        H.interval_audit()
        H.implementation()
    print('boundary cases ok')


if __name__=='__main__':tests()
