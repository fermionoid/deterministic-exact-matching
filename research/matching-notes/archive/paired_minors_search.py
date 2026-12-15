"""Finite exploration of the two-near-matching prefix certificate, not a solver.
Index by arbitrary edges; a bit-vector is an edge multiset modulo two.
"""
from functools import lru_cache
from itertools import combinations
from random import Random


class Case:
    def __init__(self,n,E):
        self.n = n
        self.E = E
        self.pins = [(1<<u)|(1<<v) for u,v,c in E]
        incident = [[] for _ in range(n)]
        self.incident = incident
        for e,(u,v,c) in enumerate(E):
            incident[u].append(e)
            incident[v].append(e)
        @lru_cache(None)
        def rec(X):
            if not X:
                return [(0,0)]
            i = (X&-X).bit_length()-1
            ret = []
            for e in incident[i]:
                m = self.pins[e]
                if m&X == m:
                    ret.extend((c+E[e][2],w+(1<<e)) for c,w in rec(X^m))
            return sorted(ret)
        self.rec = rec
        self.full = (1<<n)-1
        self.pm = rec(self.full)

    def pair(self,e,f,ori):
        a,b,w = self.E[e]
        c,d,z = self.E[f]
        if ori:
            c,d=d,c
        if a==c or b==d:
            return
        U = self.rec(self.full^(1<<a)^(1<<c))
        V = self.rec(self.full^(1<<b)^(1<<d))
        if not U or not V:
            return
        x,p = U[0]
        y,q = V[0]
        S = p^q^(1<<e)^(1<<f)
        total = x+y+w+z
        return total, S, self.valid(S), p, q

    def valid(self,S):
        live = S
        while live:
            k=0
            i = (live&-live).bit_length()-1
            root = self.E[i][0]
            u = root
            while True:
                a,b,_=self.E[i]
                u ^= a^b
                live^=1<<i
                k+=1
                if u==root:
                    break
                i=next(e for e in self.incident[u] if (live>>e)&1)
            if k%2:
                return False
        return True

    def samples(self,level=1):
        base,ref = self.pm[0]
        yield base,0,()
        for k in range(1,level+1):
            for pins in combinations(range(len(self.E)),k):
                m=0
                for e in pins:
                    m|=self.pins[e]
                if bin(m).count('1')!=2*k:
                    continue
                rest = self.rec(self.full^m)
                if not rest:
                    continue
                c,x=rest[0]
                yield c+sum(self.E[e][2] for e in pins),ref^x^sum(1<<e for e in pins),pins
        for e,f in combinations(range(len(self.E)),2):
            for o in (0,1):
                item=self.pair(e,f,o)
                if item is None:
                    continue
                w,y,ok,*_=item
                if ok:
                    yield w-base,y,(e,f,o)

    def failure(self,level=1):
        if not self.pm:
            return
        rows={}
        def clean(w):
            while w and w.bit_length() in rows:
                w ^= rows[w.bit_length()]
            return w
        lst = sorted(self.samples(level))
        j=0
        for c,x in self.pm:
            while j<len(lst) and lst[j][0]<=c:
                w = clean(lst[j][1])
                if w:
                    rows[w.bit_length()]=w
                j+=1
            w = clean(x^self.pm[0][1])
            if w:
                sig=w&-w
                for k,row in sorted(rows.items()):
                    if bin(row&sig).count('1')%2:
                        sig |= 1<<(k-1)
                return c,x,sig

    def all_violations(self,hit,roots=None):
        c,Y,sig = hit
        low,X = self.pm[0]
        print("low,target,PMs,edges",low,c,len(self.pm),len(self.E))
        edges = lambda s:[i for i in range(len(self.E)) if (s>>i)&1]
        print('X,Y,labels',edges(X),edges(Y),edges(sig))
        for e in edges(X^Y):
            if roots is not None and e not in roots:
                continue
            bad = []
            for f in edges(X^Y):
                if e==f:
                    continue
                a = []
                for k in (0,1):
                    v=self.pair(e,f,k)
                    if not v: continue
                    if v[0]<=low+c and bin(v[1]&sig).count("1")%2:
                        a.append((k,v[0]-2*low,v[2]))
                if a: bad.append((f,a))
            if bad: print(e,self.E[e],bad)


def stress(n,count,level=1):
    rng=Random(8279+n)
    for i in range(count):
        frac = rng.uniform(0.25,0.85)
        E = [(i,j,rng.randrange(0,16)) for i,j in combinations(range(n),2)
             if rng.random()<frac]
        if len(E)<n:
            continue
        z=Case(n,E)
        if not z.pm:continue
        hit=z.failure(level)
        if hit:
            print('failure',i,n,E,hit)
            z.all_violations(hit)
            return z


if __name__=='__main__':
    for n in range(4,14,2):
        print(n,flush=True)
        if stress(n,2000):
            break
