"""Near matching with endpoint charges. See hole_width.md for the reduction.
Use integer shortest paths and ordinary weighted matching, no floating LP.
The explicit kth-value implementation has XP time (Many.tail).
"""
from collections import Counter
from itertools import product
import networkx as nx
from many_forbidden import Many
from one_forbidden_hole import Solver


def shortest(n,arcs,start=None):
    dist=[0 if start is None or i==start else None for i in range(n)]
    pred=[None]*n
    for _ in range(n):
        more=False
        for u,v,c in arcs:
            if dist[u] is None:continue
            t=dist[u]+c
            if dist[v] is None or dist[v]>t:
                more=True
                dist[v]=t
                pred[v]=(u,c)
        if not more:return dist,pred
    raise AssertionError("negative cycle")


def minimum_shift(inc,L):
    """inc[v] lists (edge index,center,fee), empty at unusable holes.
    Minimize sum U_v-L_v over difference constraints. Match upper nodes
    to lower nodes by shortest path cost, and make chosen paths tight.
    """
    n=len(inc)
    z=n
    a=[]
    pairs=[]
    size=n+1
    for v,edges in enumerate(inc):
        if not edges:continue
        lo,hi=size,size+1
        size+=2
        pairs.append((lo,hi))
        if L[v]:
            left,right=L[v][0],L[v][-1]+1
            a.extend([(z,lo,0),(hi,z,0)])
        else:left=right=0
        for _,i,c in edges:
            a.extend([(i,lo,c-left),(hi,i,right-c)])
    graph=nx.Graph()
    prev={}
    for _,hi in pairs:
        d,prev[hi]=shortest(size,a,hi)
        for lo,_ in pairs:
            if d[lo] is not None:graph.add_edge(hi,lo,weight=-d[lo])
    chosen=nx.max_weight_matching(graph,maxcardinality=True)
    assert len(chosen)==len(pairs)
    residual=a.copy()
    lower_bound=sum(graph[u][v]["weight"] for u,v in chosen)
    for hi,lo in sorted(chosen):
        if hi not in prev:lo,hi=hi,lo
        v=lo
        while v!=hi:
            u,c=prev[hi][v]
            residual.append((v,u,-c))
            v=u
    d,_=shortest(size,residual)
    assert sum(d[hi]-d[lo] for lo,hi in pairs)==lower_bound
    return [d[i]-d[z] for i in range(n)],lower_bound


class Width(Solver):
    def __init__(self,n,edges,prices,shift=None):
        super().__init__(n,edges)
        if n%2==0:raise ValueError("expected odd order")
        self.L=L=[tuple(sorted(set(prices[i]))) for i in range(n)]
        if any(type(c) is not int or c not in (0,1) for row in L for c in row):
            raise ValueError("nonbinary surcharge")
        self.D={v for v in self.V if self.pm(self.V-{v}) is not None}
        if not self.D or self.split(self.V)[1]:raise ValueError("expected an active graph")
        self.count=Counter()
        inc=[[] for _ in range(n)]
        for j,(x,y,c) in enumerate(self.E):
            for u,v in ((x,y),(y,x)):
                if v in self.D:inc[v].append((j,u,c))
        optimum=None
        if shift is None:
            shift,optimum=minimum_shift(inc,L)
        if len(shift)!=n or any(type(p) is not int for p in shift):
            raise ValueError("invalid potential")
        self.p=list(shift)
        self.q=q=[0]*n
        self.gr=gr=[{} for _ in range(n)]
        for v,I in enumerate(inc):
            if not I:continue
            vals={j:shift[i]+c for j,i,c in I}
            a,b=min(vals.values()),max(vals.values())
            q[v]=b-a if not L[v] else max(0,L[v][0]-a)+max(0,b-L[v][-1]-1)
            for j,g in vals.items():
                visible=bool(L[v]) and L[v][0]<=g<=L[v][-1]+1
                gr[v].setdefault(None if visible else g,set()).add(j)
            assert len(gr[v])<=q[v]+1
        self.K=sum(q)
        if optimum is not None:assert self.K==optimum

    def inside(self,C,Q,visible,j,req):
        """Retrieve an actual state of prescribed cost in Q-j."""
        V=Q-{j}
        allow=V&visible
        holes=[v for v in sorted(allow) if C.pm(V-{v}) is not None]
        assert holes
        x=min(holes,key=lambda v:C.value(C.pm(V-{v}))+self.L[v][0])
        y=max(holes,key=lambda v:C.value(C.pm(V-{v},True))+self.L[v][-1])
        M=C.pm(V-{x})
        N=C.pm(V-{y},True)
        def visit(M):
            v=C.hole(V,M)
            d=req-C.value(M)
            if v in allow and d in self.L[v]:return v,d,M
            return None
        res=visit(M)
        if res is not None:return res
        for f in C.route(V,M,N):
            M,_=C.move(V,M,f)
            res=visit(M)
            if res is not None:return res
        for B in C.cycles(M,N):
            for M in C.flip(V,M,B):
                res=visit(M)
                if res is not None:return res
        raise AssertionError("charged interval failed")

    def solve(self,*,exhaust=False):
        V=self.V
        if len(V)==1:return {e:(0,e,frozenset()) for e in self.L[0]}
        ans={}
        for h in sorted(self.D):
            if not self.L[h]:continue
            vars_=sorted(self.D-{h})
            for assignment in product(*(self.gr[v] for v in vars_)):
                visible={v for v,label in zip(vars_,assignment) if label is None}
                ok=[True]*len(self.E)
                for v,label in zip(vars_,assignment):
                    for z,indices in self.gr[v].items():
                        if z!=label:
                            for f in indices:ok[f]=False
                ids=[i for i,a in enumerate(ok) if a and h not in self.E[i][:2]]
                C=Many(len(V),[self.E[i] for i in ids])
                R=V-{h}
                if C.pm(R) is None:continue
                self.count["branches"]+=1
                parts=C.parts(R)
                tables=[]
                sums={0:()}
                for Q in parts:
                    budget=self.K-sum(self.q[v] for v in Q)
                    budget=min(budget,len(Q)//2)
                    T=C.tail(Q,budget)
                    tables.append(T)
                    sums={v+z:tup+(z,) for v,tup in sums.items() for z in T}
                for e in self.L[h]:
                    for value,sel in sums.items():
                        t=value+e
                        if not exhaust and t in ans:continue
                        z,d,N=self.realize(C,ids,visible,h,e,parts,tables,sel)
                        assert self.hole(V,N)==z and d in self.L[z] and t==d+self.value(N)
                        ans.setdefault(t,(z,d,N))
        return ans

    def realize(self,C,ids,visible,h,e,parts,tables,sel):
        def orig(M):return frozenset(ids[j] for j in M)
        cost=list(sel)
        free=[j for j,T in enumerate(tables) if T[cost[j]] is None]
        while len(free)>1:
            self.count["shift"]+=1
            a,b=free[-2:]
            while tables[a][cost[a]] is None and tables[b][cost[b]] is None:
                cost[a]+=1
                cost[b]-=1
            free=[j for j in free if tables[j][cost[j]] is None]
        X=orig(f for j,T in enumerate(tables) if j not in free for f in T[cost[j]])
        if not free:return h,e,X
        i=free[0]
        Q=parts[i]
        s,T=cost[i],tables[i]
        a,b=min(T),max(T)
        U=self.V-Q
        M=X|orig(T[a])
        z=min(self.D&Q)
        N=self.pm(self.V-{z})
        Z=X
        for f in self.route(self.V,M,N):
            x=self.hole(U,Z)
            delta=self.value(Z)-self.value(X)
            for d in self.L[x]:
                q=s+e-delta-d
                if T.get(q) is not None:
                    self.count["low" if q<s else "high"]+=1
                    return x,d,Z|orig(T[q])
            j=self.other(f,x)
            if j in Q:
                D=delta+self.E[f][2]+self.p[j]
                assert a<=s+e-D<=b-1
                y,d,Y=self.inside(C,Q,visible,j,s+e-D+self.p[j])
                self.count["inside"]+=1
                return y,d,Z|{f}|orig(Y)
            Z,_=self.move(U,Z,f)
        raise AssertionError("inaccessible block")


def filter_cost(n,edges,r,forbid,*,bip_side=None):
    """One query. Precondition: old graph has a perfect matching.
    For a bipartite output, bip_side gives one old shore.
    """
    if n%2 or not 0<=r<=n//2:raise ValueError("bad query")
    E=list(edges)
    original=len(E)
    if Solver(n,E).pm(range(n)) is None:return None
    R=r+1
    for i in range(R):
        E.extend([(n+2*i,n+2*i+1,1),(n+2*i+1,n+2*i+2,0)])
    E.extend((n+2*R,j,0) for j in (range(n) if bip_side is None else bip_side))
    L=[(0,)]*(n+2*R+1)
    omit={c for c in forbid if 0<=c<=r}
    for c in omit:L[n+2*(r-c)]=()
    W=Width(len(L),E,L)
    assert W.K<=len(omit)
    rec=W.solve().get(r)
    if rec is None:return None
    M=frozenset(i for i in rec[2] if i<original)
    c=sum(E[i][2] for i in M)
    assert c<=r and c not in omit and len(M)==n//2
    return c,M
