"""Find fake parity trajectories in nonnegative two-deletion count equations.

Use automorphisms to take a quotient. Numerical diagnostics only. A putative
trajectory has zero entries at true support and can be added to true counts.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product,permutations
from one_forbidden_hole import Solver
import highspy as hpy


class Orbit:
    def __init__(self,n,E,canonical,levels=2,seconds=5,all_holes=True,mode="wrong"):
        self.E=E
        self.n=n
        self.Q=Q=Solver(n,E)
        V=Q.V
        inc=[[] for i in V]
        for u,v,c in E:
            inc[u].append((v,c));inc[v].append((u,c))
        self.lab=lab=[None]*n
        for i in range(n):
            if lab[i] is not None:continue
            lab[i]=0
            queue=[i]
            for j in queue:
                for k,c in inc[j]:
                    if lab[k] is None:
                        lab[k]=lab[j]^c
                        queue.append(k)
                    assert lab[k]==lab[j]^c
        self.mode=mode
        offset=int(mode=="wrong")
        self.var={}
        self.rows=[]
        self.meta={}
        @lru_cache(None)
        def canon(U):
            return canonical(U)
        self.canon=canon
        self.which={}
        def add(U):
            i=canon(U)
            if i in self.which:return i
            self.which[i]=U
            low=Q.pm(V-U)
            if low is None:
                self.meta[i]=None
                return i
            a,b=Q.value(low),Q.value(Q.pm(V-U,True))
            self.meta[i]=a,b
            for t in range(a+offset,b+1,2):
                self.var[i,t]=len(self.var)
            return i
        self.root=add(frozenset())
        self.signatures=[]
        for k in range(levels):
            if k and all_holes:
                for U in combinations(range(n),2*k):add(frozenset(U))
            work=[(key,U) for key,U in self.which.items() if len(U)==2*k]
            self.signatures.append(len(work))
            for key,U in work:
                if not self.meta[key]:continue
                d=defaultdict(Counter)
                wt=Counter()
                a,b=self.meta[key]
                for i in V-U:
                    for j,c in inc[i]:
                        if j in U:continue
                        p=add(U|{i,j})
                        if self.meta[p]:
                            assert (self.meta[p][0]+c-a)%2==0
                            assert self.meta[p][0]+c>=a and self.meta[p][1]+c<=b
                        d[i][p,c]+=1
                        if i<j and c:wt[p,c]+=1
                unique={frozenset(d[i].items()) for i in V-U}
                for t in range(a+offset,b+1,2):
                    for row in unique:
                        eq=Counter({(key,t):-1})
                        for (v,c),count in row:eq[v,t-c]+=count
                        self.add(eq)
                    eq=Counter({(key,t):-t})
                    for (v,c),count in wt.items():eq[v,t-1]+=count
                    self.add(eq)
        self.signatures.append(len(self.which)-sum(self.signatures))
        self.h=h=hpy.Highs()
        h.setOptionValue("output_flag",False)
        h.setOptionValue("threads",1)
        h.setOptionValue("time_limit",float(seconds))
        for u,t in self.var:h.addCol(0,int(t in self.meta[u]),hpy.kHighsInf,0,[],[])
        for eq in self.rows:h.addRow(0,0,len(eq),list(eq),list(eq.values()))

    def add(self,d):
        eq={self.var[k]:c for k,c in d.items() if k in self.var and c}
        if eq:self.rows.append(eq)

    def test(self):
        assert self.mode=="wrong"
        i=[x for (u,t),x in self.var.items() if u==self.root]
        self.h.addRow(1,1,len(i),i,[1]*len(i))
        self.h.run()
        q=self.h.getModelStatus()
        if q==hpy.HighsModelStatus.kOptimal:
            self.x=self.h.getSolution().col_value
            return {t:round(self.x[j],7) for (u,t),j in self.var.items() if u==self.root}
        return self.h.modelStatusToString(q)

    def suppress(self,t):
        assert self.mode=="correct" and t not in self.meta[self.root]
        j=self.var[self.root,t]
        self.h.changeColBounds(j,0,0)
        self.h.run()
        q=self.h.getModelStatus()
        self.h.changeColBounds(j,0,hpy.kHighsInf)
        if q==hpy.HighsModelStatus.kOptimal:
            self.x=self.h.getSolution().col_value
            return {s:round(self.x[v],7) for (u,s),v in self.var.items() if u==self.root}
        return self.h.modelStatusToString(q)


def grid(q):
    # Four sides of a square with q^2 vertices per side. Adjacent sides
    # use only the common coordinate, of cardinality q, to determine edges.
    V=list(product(range(4),range(q),range(q)))
    idx={v:i for i,v in enumerate(V)}
    E=[(idx[i,a,b],idx[(i+1)%4,b,c],i%2)
       for i,a,b,c in product(range(4),range(q),range(q),range(q))]
    def key(U):
        best=None
        for pi in permutations(tuple(V[j] for j in U)):
            for start in [0,2]:
                for flip in [False,True]:
                    table=[{} for _ in range(4)]
                    res=[]
                    for i,a,b in pi:
                        if flip:i,a,b=1-i,b,a
                        i=(i+start)%4
                        L=table[i];R=table[(i+1)%4]
                        res.append((i,L.setdefault(a,len(L)),R.setdefault(b,len(R))))
                    z=tuple(res)
                    if best is None or z<best:best=z
        return best
    return len(V),E,key


def cyclic(m,blue,red):
    assert m%2==0 or all(x%2==0 for x in blue+red)
    E=[(i,m+(i+j)%m,c) for i in range(m) for c,A in enumerate((blue,red)) for j in A]
    def key(U):
        return min(tuple(sorted((m*(i//m^f)+(s+(1-2*f)*(i%m))%m) for i in U))
                   for s in range(m) for f in range(2))
    return 2*m,E,key


if __name__=="__main__":
    for q in range(2,6):
        g=Orbit(*grid(q))
        print("grid",q,g.signatures,len(g.var),len(g.rows),g.test(),flush=True)
        g.canon.cache_clear()
    for m in (8,10,12,14,16,18):
        for A in ([1,3],[1,5],[1,7],[1,3,7]):
            g=Orbit(*cyclic(m,[0,2],A))
            print("cyclic",m,A,g.signatures,len(g.var),len(g.rows),g.test(),flush=True)
            g.canon.cache_clear()
