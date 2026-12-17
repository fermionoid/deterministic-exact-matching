from check_tree_cycle import all_pm
from itertools import product
from cycle_span import pc,bits,insert
from functools import lru_cache
import highspy as hs
def coords(rows,eq):
    T={}
    for a,b in eq:
        while a:
            i=a.bit_length()-1
            if i in T:
                r,s=T[i];a^=r;b^=s
            else:T[i]=a,b;break
        if not a and b:return
    def reduce(a):
        b=0
        for i in sorted(T,reverse=True):
            if a>>i&1:a^=T[i][0];b^=T[i][1]
        return a,b
    F={}
    for r in rows:insert(F,reduce(r)[0])
    for v in range(1<<len(F)):
        z=sum(1<<i for j,i in enumerate(F.keys()) if v>>j&1)
        for i in sorted(T):z|=(T[i][1]^(pc(z&T[i][0])%2))<<i
        yield z
class PathRules:
    def __init__(self,n,K,rules,parallel=False):
        self.n=n;self.K=K
        self.N=N=2*n+2*K
        self.base=[(2*i,2*i+1) for i in range(n+K)]
        self.E=E=[(2*i+1,(2*i+2)%(2*n)) for i in range(n)]
        self.R=R=[]
        def edge(u,v):
            e=tuple(sorted((u,v)))
            if parallel or e not in E:E.append(e)
            return 1<<(len(E)-1 if parallel else E.index(e))
        def path(e,r):
            u,v=e
            x=0
            for a in r:
                w=2*(n+abs(a)-1)+(a<0)
                x|=edge(u,w)
                u=w^1
            return x|edge(u,v)
        for i,q,A,B in rules:
            assert len(set(map(abs,A+B)))==len(A+B)
            x=path(((2*i+2)%(2*n),2*q),A)
            y=path((2*i+1,2*q+1),B)
            R.append((1<<i,x|y))
        self.Y=(1<<n)-1
        self.P=[sum(1<<j for j in J if j<len(E)) for w,p,J in all_pm(N,[(x,y,0,0) for x,y in E+self.base])]
    def solve(self,show=False):
        E,P,R,Y=self.E,self.P,self.R,self.Y
        P=[s for s in P if s not in(0,Y)]
        C=hs.Highs()
        C.setOptionValue("output_flag",False)
        C.setOptionValue("threads",1)
        c=C.addVariables(len(E),lb=-hs.kHighsInf)
        def cost(x):return sum(c[i] for i in bits(x))
        C.addConstr(cost(Y)>=1)
        for x,y in R:C.addConstr(cost(x)>=cost(y)+1)
        for s in P:C.addConstr(cost(s)>=1)
        C.run()
        if C.getModelStatus()==hs.HighsModelStatus.kInfeasible:return
        Q=[(x^y,0) for x,y in R]+[(Y,1)]
        for t,z in enumerate(coords(P,Q)):
            V=[s for s in P if pc(z&s)%2]
            T=[C.addConstr(cost(s)>=cost(Y)+1) for s in V]
            C.run()
            if C.getModelStatus()==hs.HighsModelStatus.kOptimal:
                W=[round(u,7) for u in C.getSolution().col_value]
                def value(s):return sum(W[i] for i in bits(s))
                if value(Y)>=.9 and all(value(s)>=(pc(z&s)%2)*value(Y)+.9 for s in P) and all(value(x)>=value(y)+.9 for x,y in R):
                    return z,W
            for h in T[::-1]:C.removeConstr(h)
        if show:print('tags tried',t+1)
    def data(self,z,W):
        return [(u,v,W[i],(z>>i)&1) for i,(u,v) in enumerate(self.E)]+[(u,v,0,0) for u,v in self.base]
def attempt(n,K,rules,parallel=False,show=False):
    C=PathRules(n,K,rules,parallel)
    if show:print('E',C.E,'R',C.R,'P',len(C.P))
    ans=C.solve(show=show)
    if ans:
        print(n,K,'rules',rules,'ans',ans,'graph',C.data(*ans),flush=True)
        return C,ans
if __name__=='__main__':
    b=[(0,2,[2],[1]),(1,0,[3],[2]),(2,1,[1],[3])]
    for alt in [[1,-2],[-2,1],[1,2],[1]]:
        for copy in [False,True]:
            attempt(3,3,b[:2]+[(2,1,alt,[3])],copy,True)
