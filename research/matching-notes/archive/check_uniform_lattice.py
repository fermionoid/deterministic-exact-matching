"""Check prefixwise integer membership, not just real rank or parity."""
from uniform_holes import *
from paired_minors_search import Case
from itertools import combinations
from random import Random

class ZSpan:
    def __init__(self):
        self.rows={}
    def add(self,v):
        for i in range(len(v)):
            if not v[i]:continue
            if i not in self.rows:
                self.rows[i]=v if v[i]>0 else [-x for x in v]
                break
            u=self.rows[i]
            while v[i]:
                q=u[i]//v[i]
                u,v=v,[x-q*y for x,y in zip(u,v)]
            self.rows[i]=u if u[i]>0 else [-x for x in u]
    def has(self,v):
        for i in range(len(v)):
            if not v[i]:continue
            if i not in self.rows or v[i]%self.rows[i][i]:return False
            q=v[i]//self.rows[i][i]
            v=[x-q*y for x,y in zip(v,self.rows[i])]
        return True

def verify(seed=76641,rounds=50):
    rng=Random(seed)
    cases=records=checks=apex_count=0
    even_rows=even_checks=0
    for n in [1,3,5,7,9,11]:
        for r in range(rounds):
            E=[]
            for u,v in combinations(range(n),2):
                if v-u not in (1,n-1) and rng.random()>.25:continue
                for j in range(1+int(rng.random()<.08)):
                    E.append((u,v,rng.randrange(-4,8) if r%7 else 0,rng.randrange(2)))
            g=Case(n,[e[:3] for e in E])
            Q=[g.rec(g.full^(1<<h)) for h in range(n)]
            A=[t[0][0] for t in Q]
            L=[(u,v,w+A[u]+A[v],p)for u,v,w,p in E]
            cols=catalog(n,iter(L))
            records+=len(cols)
            A0=sum(A)
            allm=sorted((w+A0-A[h],s) for h,rows in enumerate(Q) for w,s in rows)
            g.rec.cache_clear()
            i=0
            B=ZSpan()
            for w,s in allm:
                while i<len(cols) and cost(cols[i],L)<=w:
                    C=set(cols[i]); i+=1
                    B.add([1]+[int(e in C) for e in range(len(E))])
                assert B.has([1]+[(s>>e)&1 for e in range(len(E))]),(n,w,s,L,cols)
                checks+=1
            for h,rows in enumerate(Q):
                for c in [0,0,rng.randrange(6)]:
                    E.append((n,h,-A[h]+c,rng.randrange(2)))
            rng.shuffle(E)
            g=Case(n+1,[e[:3] for e in E])
            even=apex_catalog(n+1,iter(E),n)
            even_rows+=len(even)
            B=ZSpan()
            i=0
            for w,s in g.pm:
                while i<len(even) and cost(even[i],E)<=w:
                    C=set(even[i])
                    B.add([1]+[int(e in C) for e in range(len(E))])
                    i+=1
                assert B.has([1]+[(s>>e)&1 for e in range(len(E))])
                even_checks+=1
            p=sum(e[3]<<i for i,e in enumerate(E))
            for b in [0,1]:
                want=min((w for w,m in g.pm if bin(p&m).count("1")%2==b),default=None)
                res=apex(n+1,iter(E),n,b)
                assert want==(res and res[0])
                apex_count+=1
            g.rec.cache_clear()
            cases+=1
        print(n,cases,records,checks,apex_count,flush=True)
    print("apex_catalog rows, checks",even_rows,even_checks)

if __name__=="__main__":verify()
