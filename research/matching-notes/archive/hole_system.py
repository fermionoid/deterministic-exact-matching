"""Exploratory LP for positive matching polynomials on small hole sets.

Uses floating point for screening only. No exact conclusion from solver
status. The small reference match counts are exponential, used for tests.
"""
from itertools import combinations
from functools import lru_cache
from random import Random
from collections import Counter
import highspy as hp

class Instance:
    def __init__(self,n,E,depth=2,lower=True,top=False,force_truth=False,poly_bound=True,seconds=4):
        self.n,self.E=n,list(E)
        inc=[[] for _ in range(n)]
        for u,v,w in self.E:
            inc[u].append((v,w))
            inc[v].append((u,w))
        full=(1<<n)-1
        @lru_cache(None)
        def truth(U):
            if U==full:return Counter({0:1})
            a=(~U&full)
            i=(a&-a).bit_length()-1
            S=Counter()
            for j,w in inc[i]:
                if U>>j&1:continue
                for t,k in truth(U|(1<<i)|(1<<j)).items():
                    S[t+w]+=k
            return S
        self.truth=truth
        self.h=h=hp.Highs();h.setOptionValue("output_flag",False)
        h.setOptionValue("time_limit",float(seconds))
        h.setOptionValue("threads",1)
        self.var=var={}
        self.lo={}
        self.holes={}
        for k in range(min(n//2,depth)+1):
            for W in combinations(range(n),2*k):
                U=sum(1<<j for j in W)
                count=truth(U)
                if not count:continue
                self.holes[U]=k
                a,b=min(count),max(count)
                for t in range(a,b+1):
                    var[U,t]=len(var)
                    lb=int(lower and t in (a,b))
                    ub=hp.kHighsInf
                    if poly_bound:ub=max(1,len(E))**(n//2-k)
                    if force_truth and not count[t]:ub=0
                    if top and t in (a,b):ub=lb=count[t]
                    self.lo[U,t]=lb,ub
                    h.addCol(0,lb,ub,0,[],[])
        self.rows=0
        def row(coeff):
            inds=[];values=[]
            for key,z in coeff.items():
                if z and key in var:
                    inds.append(var[key]);values.append(z)
            if inds:
                h.addRow(0,0,len(inds),inds,values)
                self.rows+=1
        for U,k in self.holes.items():
            if k>=depth or 2*k==n:continue
            a,b=min(truth(U)),max(truth(U))
            # Relations for every possible total, not just the parent support.
            for t in range(n//2-k+1):
                red=Counter({(U,t):-t})
                for i in range(n):
                    if U>>i&1:continue
                    deg=Counter({(U,t):-1})
                    for j,w in inc[i]:
                        if U>>j&1:continue
                        key=U|(1<<i)|(1<<j),t-w
                        deg[key]+=1
                        if w and i<j:red[key]+=1
                    row(deg)
                row(red)
    def test(self,t,absent=True,U=0,show=False):
        key=U,t
        if key not in self.var:return absent
        i=self.var[key];a,b=self.lo[key]
        if absent and a:return False
        if not absent and not b:return False
        h=self.h
        if absent:h.changeColBounds(i,0,0)
        else:h.changeColBounds(i,max(1,a),b)
        h.run()
        status=h.getModelStatus()
        if show and status==hp.HighsModelStatus.kOptimal:
            x=h.getSolution().col_value
            print("root",dict((t,x[j]) for (u,t),j in self.var.items() if not u))
        h.changeColBounds(i,a,b)
        if status==hp.HighsModelStatus.kOptimal:return True
        if status==hp.HighsModelStatus.kInfeasible:return False
        raise ValueError(h.modelStatusToString(status))
    def undecided(self):
        C=self.truth(0)
        return [t for t in range(min(C)+1,max(C)) if self.test(t,absent=bool(C[t]))] if C else []
def sample(n,depth,rank=0,seed=919):
    R=Random(seed+n+depth)
    stats=Counter()
    first={}
    for i in range(rank):
        density=R.uniform(.25,.8)
        E=[(u,v,R.randrange(2)) for u,v in combinations(range(n),2)
           if v==u+1 or v-u==n-1 or R.random()<density]
        g=Instance(n,E,depth)
        c=g.truth(0)
        stats["all"]+=max(c)-min(c)+1
        for t in g.undecided():
            tag="yes" if c[t] else "no"
            stats[tag]+=1
            if tag not in first:
                first[tag]=E,t
                print("first",tag,n,depth,E,t,c,flush=True)
    print(n,depth,stats,flush=True)
    return first
if __name__=="__main__":
    for n in [6,8,10,12]:
        sample(n,2,24)
