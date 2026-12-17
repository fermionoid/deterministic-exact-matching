"""Symmetric reduction of positive cofactor constraints for type blow-ups.

Diagnostic use only. The feasibility tests use floating-point arithmetic.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,product
from math import factorial
from random import Random
import highspy as H


class Typed:
    def __init__(self,n,e,depth=2,seconds=2.0,ex=0,exact=True):
        self.n=n=tuple(n)
        r=len(n)
        self.tot=N=sum(n)//2
        assert 2*N==sum(n)
        self.depth=depth
        self.inc=inc=[[] for i in n]
        self.E=e=sorted({(min(i,j),max(i,j),c) for i,j,c in e})
        for i,j,c in e:
            inc[i].append((j,c))
            if j!=i:inc[j].append((i,c))

        @lru_cache(None)
        def delete(v,i,j):
            q=list(v)
            q[i]-=1;q[j]-=1
            return tuple(q)

        @lru_cache(None)
        def truth(v):
            if max(v)==0:return Counter({0:1})
            i=min((i for i,x in enumerate(v) if x),
                key=lambda i:sum(v[j]-(i==j) for j,c in inc[i]))
            a=Counter()
            for j,c in inc[i]:
                h=v[j]-(i==j)
                if not h:continue
                for t,num in truth(delete(v,i,j)).items():a[t+c]+=num*h
            return a
        self.truth=truth
        self.delete=delete
        self.var={}
        self.bounds={}
        self.equal=[]
        self.group=group={}
        self.mark={}
        for q in range(min(depth,N)+1):
            for I in combinations_with_replacement(range(r),2*q):
                v=list(n)
                for a in I:v[a]-=1
                v=tuple(v)
                if min(v)<0:continue
                f=truth(v)
                if not f:continue
                layer=group.setdefault(q,[])
                layer.append(v)
                for t in range(min(f),max(f)+1):
                    self.var[v,t]=len(self.var)
                    lb=int(t in (min(f),max(f)))
                    ub=H.kHighsInf
                    if ex and lb:lb=ub=f[t]
                    if exact and not q and t in (min(f),max(f)):lb=ub=f[t]
                    self.bounds[v,t]=lb,ub
        for q,states in group.items():
            if q>=depth or q>=N:continue
            for v in states:
                for t in range(N-q+1):
                    red=Counter({(v,t):-t})
                    for i,rows in enumerate(inc):
                        if not v[i]:continue
                        eq=Counter({(v,t):-1})
                        for j,c in rows:
                            h=v[j]-(i==j)
                            if not h:continue
                            nm=(delete(v,i,j),t-c)
                            eq[nm]+=h
                            if c and i<=j:red[nm]+=v[i]*h//(1+(i==j))
                        self.add(eq)
                    self.add(red)
        self.h=h=H.Highs()
        h.setOptionValue("output_flag",False)
        h.setOptionValue("time_limit",float(seconds))
        h.setOptionValue("threads",1)
        for lb,ub in self.bounds.values():
            h.addCol(0,lb,ub,0,[],[])
        for row in self.equal:h.addRow(0,0,len(row),list(row),list(row.values()))

    def add(self,d):
        row={self.var[k]:a for k,a in d.items() if k in self.var and a}
        if row:self.equal.append(row)
        assert sum(self.truth(v)[t]*a for (v,t),a in d.items())==0

    def violation(self,k):
        j=self.var[k]
        lo,hi=self.bounds[k]
        if lo:return False
        u,t=k
        y=self.truth(u)[t]
        h=self.h
        h.changeColBounds(j,0 if y else 1,0 if y else hi)
        h.run()
        stat=h.getModelStatus()
        if stat==H.HighsModelStatus.kInfeasible:ok=False
        elif stat==H.HighsModelStatus.kOptimal:
            x=h.getSolution().col_value
            self.last={key:x[ix] for key,ix in self.var.items()}
            ok=True
        else:ok=None
        h.changeColBounds(j,lo,hi)
        return ok

    def run(self):
        f=self.truth(self.n)
        if not f:return []
        return [(i,bool(f[i])) for i in range(min(f)+1,max(f)) if self.violation((self.n,i))]

    def close(self):
        self.truth.cache_clear()
        self.delete.cache_clear()


def search(r,q,samples,seed=527,depth=2,bip=False):
    rng=Random(seed)
    stats=Counter()
    for i in range(samples):
        if bip:
            n=[q]*r*2
            E=[(u,v+r,rng.randrange(2)) for u,v in product(range(r),repeat=2) if
               (u-v)%r in [0,1] or rng.random()<.33]
        else:
            n=[q]*r
            if sum(n)%2:n[0]+=1
            E=[(u,v,rng.randrange(2)) for u,v in combinations_with_replacement(range(r),2)
               if v-u in [1,r-1] or rng.random()<.44]
        g=Typed(n,E,depth=depth,exact=False)
        f=g.truth(g.n)
        if f:
            for t in range(min(f)+1,max(f)):
                result=g.violation((g.n,t))
                key=result,bool(f[t])
                if result and not stats[key]:
                    print("violation",key,n,E,t,f,
                          [(x,round(y,4)) for (v,x),y in g.last.items() if v==g.n],flush=True)
                stats[key]+=1
        g.close()
    print(r,q,depth,bip,stats,flush=True)


if __name__=="__main__":
    for bip in (False,True):
        for r,q,loops in ((3,4,90),(4,4,120),(5,3,90),(6,2,70)):
            search(r,q,loops,depth=2,bip=bip)
