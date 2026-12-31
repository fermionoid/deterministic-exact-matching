"""Construct local descriptions using the leftmost marked leaf as owner."""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations
from math import factorial,prod
from blue_pf import pf,primes,WidthExceeded
from blue_regions import Regions
from blue_tree import leaf_tree


@lru_cache(None)
def profiles(s):
    """Ordered binary tree shapes. Each leaf owns a list of right siblings."""
    table=[(),(((),),)]
    for size in range(2,s+1):
        out=[]
        for h in range(1,size):
            for L in table[h]:
                for R in table[size-h]:
                    out.append((L[0]+(h,),)+L[1:]+tuple(tuple(i+h for i in a) for a in R))
        table.append(tuple(out))
    return table[s]


class Templates:
    def __init__(self,n,blue,red,k,tree=None):
        self.n=n
        self.blue=blue
        self.red=red
        self.k=k
        self.s=2*k
        self.reg=Regions(n,blue,tree if tree is not None else leaf_tree(n,blue))
        self.step=self.reg.width+(2*self.reg.N+1).bit_length()
        # One low field for a sum of blue edge codes. Other fields specify
        # the upper tree node number and its state on each non-first chain.
        self.low=len(blue)+(2*self.s+2).bit_length()
        self.bound=self.low+(self.s-1)*self.step+2
        self._cache={}

    def options(self,v,top,siblings):
        key=v,top,siblings
        if key in self._cache:
            return self._cache[key]
        reg=self.reg
        e=reg.m+v
        initial=reg.cover[e].index(1<<v)
        anc=reg.ancestors(e)
        def field(j,upper,state):
            return ((upper<<reg.width)|state)<<(self.low+(j-1)*self.step)
        data=[]
        todo=[(e,initial,0,1,0)]
        while todo:
            i,u,j,sig,code=todo.pop()
            if j==len(siblings):
                if not top:
                    f=reg.entry(reg.root,i,0,u)
                    if f is not None:
                        data.append((sig*f[2],code+f[1]))
                    continue
                for a,turn in anc[:reg.depth[i]]:
                    if turn!=1: continue
                    r=reg.child[a][1]
                    for st,(_,z,g) in reg.table[r].get((i,u),{}).items():
                        data.append((sig*g,code+z-field(top,r,st)))
                continue
            for a,turn in anc[:reg.depth[i]]:
                if turn: continue
                l,r=reg.child[a]
                for st,(_,z,g) in reg.table[l].get((i,u),{}).items():
                    for m in range(len(reg.cover[r])):
                        val=reg.merge(a,st,m)
                        if val is None: continue
                        U,h=val
                        todo.append((a,U,j+1,sig*g*h,code+z+field(siblings[j],r,m)))
        self._cache[key]=data
        return data

    def jobs(self):
        """Yield slot -> edge -> list[(sign,hash)], with no red tuple search."""
        n=self.n
        for T in profiles(self.s):
            Q=[[self.options(v,j,js) for v in range(n)] for j,js in enumerate(T)]
            allowed={}
            for a in range(self.s):
                for b in range(self.s):
                    if a==b: continue
                    rows={}
                    for i,(u,v) in enumerate(self.red):
                        if Q[a][u] and Q[b][v]:
                            rows[i]=[(g*h,x+y) for g,x in Q[a][u] for h,y in Q[b][v]]
                    if rows:
                        allowed[a,b]=rows
            for p in permutations(range(self.s)):
                # An unordered red matching appears in its leaf order once.
                if any(p[2*i+2]<p[2*i] for i in range(self.k-1)): continue
                pairs=list(zip(p[::2],p[1::2]))
                if not all(t in allowed for t in pairs): continue
                sig=(-1)**(sum(u>v for a,u in enumerate(p) for v in p[a+1:])%2)
                yield sig,[allowed[t] for t in pairs]

    def evaluate(self,job,p):
        """The polynomial at a single template and a single modulus."""
        sign,slots=job
        sc=self.reg.scores
        m=self.reg.m
        rem=(lambda x:x%p) if p else (lambda x:x)
        E=[(u,v,{(0,sc[i],rem((-1)<<i)):1}) for i,(u,v) in enumerate(self.blue)]
        for i,(u,v) in enumerate(self.red):
            t=defaultdict(int)
            for j,R in enumerate(slots):
                for w,z in R.get(i,()):
                    t[1<<j,sc[m+u]+sc[m+v],rem(z)]+=w
            if t:
                E.append((u,v,{a:b for a,b in t.items() if b}))
        return {e:sign*c for (q,e,r),c in pf(self.n,E,p).items()
                if q==(1<<self.k)-1 and not r and c}

    def solve(self):
        jobs=list(self.jobs())
        if not jobs: return False
        # Arbitrary extra moduli are sound for returning YES only.
        for job in jobs:
            if self.evaluate(job,1): return True
        A=factorial(self.k)*sum(prod(max(len(terms) for terms in slot.values()) for slot in slots)
              for _,slots in jobs)
        hard=[]
        for job in jobs:
            try:
                if self.evaluate(job,0): return True
            except WidthExceeded:
                hard.append(job)
        if not hard:
            return False
        candidates=primes()
        for _ in range(2*A*self.bound+1):
            p=next(candidates)
            for job in hard:
                if self.evaluate(job,p): return True
        return False


def subset_decide(n,blue,red,k):
    """Fallback for n <= 3*k. Each mask stores the reachable red counts."""
    nexts=[[] for _ in range(n)]
    for color,E in enumerate((blue,red)):
        if color==0 and 2*k==n: continue
        for u,v in E:
            nexts[u].append((1<<v,color))
    layer={(1<<n)-1:1}
    for _ in range(n//2):
        after=defaultdict(int)
        for mask,counts in layer.items():
            low=mask&-mask
            for b,color in nexts[low.bit_length()-1]:
                if mask&b:
                    after[mask^low^b]|=counts<<color
        layer=after
        if not layer: return False
    return bool(layer.get(0,0)>>k&1)


def decide(n,edges,k):
    if n%2 or k<0 or k>n//2 or n>2*len(edges):
        return False
    if n==0:
        return True
    blue,red=([*sorted({(min(u,v),max(u,v)) for u,v,w in edges
                         if w==b and u!=v})] for b in (0,1))
    if k>len(red) or n//2-k>len(blue):
        return False
    if n<=3*k:
        return subset_decide(n,blue,red,k)
    if k==0:
        tab=Regions(n,blue,leaf_tree(n,blue))
        return tab.entry(tab.root,None,0,0) is not None
    return Templates(n,blue,red,k).solve()


def witness(n,edges,k):
    if not decide(n,edges,k): return None
    kept=list(range(len(edges)))
    for e in range(len(edges)):
        cand=[i for i in kept if i!=e]
        if decide(n,[edges[i] for i in cand],k):
            kept=cand
    return kept
