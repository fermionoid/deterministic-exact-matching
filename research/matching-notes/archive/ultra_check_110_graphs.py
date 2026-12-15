"""Exhaustive endpoint matching oracle, including odd exterior cycles and ties."""
from interval_savings import solve
from math import inf
from itertools import combinations
from collections import Counter
from random import Random

counts=Counter()
R=Random(78812)
def edge(u,v):return tuple(sorted((u,v)))
def pm(V,E):
    if not V:
        yield frozenset()
        return
    i=min(V)
    for e in sorted(E):
        if i in e and set(e)<=V:
            for m in pm(V-set(e),E):
                yield m|{e}
class Graph:
    def __init__(self,n,f):
        self.n=n
        self.C={edge(i,(i+1)%n) for i in range(n)}
        self.F=[(n+2*i,n+2*i+1) for i in range(f)]
        self.O=set(range(n,n+2*f))
        self.V=set(range(n))|self.O
        self.e={a:(0,0) for a in self.C|set(self.F)}
    def insert(self,u,v,w,t):
        a=edge(u,v)
        assert a not in self.e and set(a)<=self.V and u!=v
        self.e[a]=(w,t)
    def price(self,m):return sum(self.e[a][0] for a in m)
    def tag(self,m):return sum(self.e[a][1] for a in m)%2
    def decompose(self,m,idx,u,v):
        mate={s:t for a,b in m for s,t in ((a,b),(b,a))}
        fmate={s:(t,i) for i in idx for a,b in [self.F[i]] for s,t in ((a,b),(b,a))}
        def walk(x,terminal):
            L=set()
            mask=0
            while True:
                y=mate[x]
                L.add(edge(x,y))
                if y==terminal:return L,mask
                x,i=fmate[y]
                assert not (mask>>i)&1
                mask|=1<<i
                if x==terminal:return L,mask
        path,mask=walk(u,v)
        rem=m-path
        cycles=[]
        while rem:
            x=min(rem)[0]
            item,bits=walk(x,x)
            cycles.append((self.price(item),self.tag(item)))
            rem=rem-item
        return self.price(path),self.tag(path),mask,cycles
    def query(self,idx,inside,exceptions):
        V={v for i in idx for v in self.F[i]}
        E=set(self.e)-self.C
        opts=[]
        for u,v in combinations(range(self.n),2):
            ms=list(pm(V|{u,v},E))
            if not ms:continue
            if inside:
                # Exhaust all matchings and retain the cheapest path per tag and used set.
                best={}
                for m in ms:
                    cost,tag,b,cycles=self.decompose(m,idx,u,v)
                    best[tag,b]=min(cost,best.get((tag,b),inf))
                opts.extend((u,v,c,t,b) for (t,b),c in best.items())
                continue
            ordinary=min(map(self.price,ms))
            for tag in range(2):
                L=[m for m in ms if self.tag(m)==tag]
                if not L:continue
                cost=min(map(self.price,L))
                if not exceptions and cost!=ordinary:continue
                reps=[self.decompose(m,idx,u,v) for m in L if self.price(m)==cost]
                dirty=[a for a in reps if any(t for c,t in a[3])]
                if dirty:
                    counts['drop']+=1
                    if len(dirty)!=len(reps):counts['tie']+=1
                    continue
                alt,p,mask,extra=reps[-1]
                assert alt==cost and p==tag and all(c==0 for c,t in extra)
                opts.append((u,v,alt,p,int(cost!=ordinary)))
        return opts
    def run(self):
        rows=list(pm(self.V,set(self.e)))
        if min(map(self.price,rows))!=0:return
        real=min((self.price(m) for m in rows if self.tag(m)),default=inf)
        outer=min((self.price(m) for m in pm(self.O,set(self.e)) if self.tag(m)),default=inf)
        F=set(range(len(self.F)))
        neg=self.query(F,False,True)
        first=solve(self.n,neg)
        best=min(outer,first[0] if first else inf)
        if first and first[0]==real and any(neg[i][4] for s,i in first[1]):
            counts['uses exception']+=1
        costs=[]
        for b in range(len(F)+1):
            for sel in combinations(sorted(F),b):
                Z=set(sel)
                B=self.query(Z,True,False)
                A=self.query(F-Z,False,False)
                result=solve(self.n,A,B)
                if result:
                    seen=0
                    for side,i in result[1]:
                        if side:
                            assert not seen & B[i][4]
                            seen|=B[i][4]
                    assert seen & sum(1<<i for i in F-Z)==0
                    if seen and result[0]==real:counts['optimal positive mask']+=1
                    best=min(best,result[0])
            costs.append(best)
            assert best>=real,(self.e,real,best)
        assert best==real,(self.e,real,best)
        counts['graphs']+=1
        if real==inf:counts['no odd']+=1
        if real!=inf and real==outer:counts['outer wins']+=1
        if costs[0]>real:counts['needs Z']+=1
        return real,outer,first and first[0],costs

def special():
    # Only a full 3-chord tree can be odd. Its two price-maximizing leaves
    # consume the entire exterior. Disallowing even one bit must block it.
    for m in (1,2,3,4):
        G=Graph(6,m)
        G.insert(0,3,0,0)
        p=[1]+list(range(6,6+2*m))+[5]
        for i in range(0,len(p)-1,2):G.insert(p[i],p[i+1],int(i==0),int(i==0))
        G.insert(2,4,0,0)
        result=G.run()
        print("mandatory",m,result)
        assert result==(1,inf,None,[inf]*m+[1])
    G=Graph(6,2)
    for row in [(0,3,0,0),(1,6,2,1),(5,7,0,0),(2,8,3,0),(4,9,0,0)]:G.insert(*row)
    assert G.run()==(5,inf,None,[inf,inf,5])
    # High opposite-tag direct edge or a cheaper path plus a pure odd cycle.
    for price in (0,7):
        G=Graph(6,3)
        for row in [(0,3,price,1),(0,6,0,0),(3,7,0,0),(9,10,price,1),(8,11,0,0)]:
            G.insert(*row)
        before=counts['tie']
        res=G.run()
        print("dirty representative",price,res)
        assert res==(price,price,None,[price]*4) and counts['tie']>before
    # An ordinary query must delete the resource of an internal leaf.
    G=Graph(8,1)
    for row in [(0,8,0,0),(2,9,0,0),(4,8,2,1),(6,9,0,1),(1,5,0,0),(3,7,0,1),(0,2,1,0)]:
        G.insert(*row)
    assert G.run()==(3,inf,None,[inf,3])
    # A true optimum requiring an exceptional price, with large signed entries.
    big=1<<17000
    G=Graph(6,1)
    for row in [(0,3,big,0),(1,5,1,1),(2,4,-big,0),(1,6,0,0),(5,7,0,0)]:
        G.insert(*row)
    assert G.run()==(1,inf,1,[1,1])
    # A minimum query with a positive-cost external cycle in its parity class.
    G=Graph(6,3)
    for row in [(0,3,9,1),(0,6,0,0),(3,7,0,0),(9,10,4,1),(8,11,0,0)]:
        G.insert(*row)
    assert G.run()==(4,4,None,[4]*4)

def randomtests():
    for _ in range(440):
        n=R.choice([4,6,6,8])
        G=Graph(n,R.randrange(4))
        for u,v in combinations(sorted(G.V),2):
            if (u,v) in G.e:continue
            if R.random()<.25:
                G.insert(u,v,R.choice([-1,0,0,0,1,1,2,3]),R.randrange(2))
        G.run()
if __name__=="__main__":
    special()
    randomtests()
    print("graph",counts)

