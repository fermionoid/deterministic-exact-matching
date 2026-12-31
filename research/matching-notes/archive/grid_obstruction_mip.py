"""Search for a forbidden interval decomposition using sparse countermodels."""
import highspy as hp
from grid_cycle import *

class Model:
    def __init__(self,n,E,variant='A',seconds=4,seed=7,verbose=False,fixedsig=None,cap=5,fixedscale=False):
        self.n=n;self.E=E
        N=self.N=max(max(a,b) for a,b,c in E)+1
        h=self.h=hp.Highs()
        h.setOptionValue('threads',1);h.setOptionValue('output_flag',verbose)
        h.setOptionValue('time_limit',float(seconds))
        h.setOptionValue('random_seed',seed)
        h.setOptionValue('mip_max_nodes',5000)
        self.off=off=n+N//2
        self.cols=0
        def var(l=0,u=1,kind=True):
            j=self.cols;self.cols+=1
            h.addCol(0,l,u,0,[],[])
            if kind:h.changeColIntegrality(j,hp.HighsVarType.kInteger)
            return j
        def row(d,l=-hp.kHighsInf,r=hp.kHighsInf):
            h.addRow(l,r,len(d),list(d),list(d.values()))
        self.labels={i:var() if fixedsig is None else var(fixedsig>>i&1,fixedsig>>i&1) for i in range(off,len(E))}
        self.costs={i:var(-cap*100,cap*100,False) for i in range(off,len(E))}
        s=self.scale=var(100 if fixedscale else 1,100,False)
        inc=[0]*N;support=[]
        for i,(a,b,c) in enumerate(E):
            inc[a]|=1<<i;inc[b]|=1<<i
            support.append((1<<a)|(1<<b))
        @lru_cache(None)
        def enum(W):
            if not W:return [0]
            i=(W&-W).bit_length()-1
            return [(1<<e)|q for e in members(inc[i]) if W&support[e]==support[e] for q in enum(W^support[e])]
        V=(1<<N)-1
        X=(1<<(N//2))-1;Y=((1<<n)-1)*((1<<(N//2))+1)^X
        self.X=X;self.Y=Y
        def one(M):
            return M>>(off-1)&1
        self.single={}
        def sigma(M):
            R=M>>(off-1)
            if R in self.single:return self.single[R]
            z=var()
            S=list(members(M>>off))
            d={self.labels[i+off]:1 for i in S}
            d[z]=-1
            if S:d[var(0,(len(S)+1)//2)]=-2
            row(d,-one(M),-one(M))
            self.single[R]=z
            return z
        def sumc(M):
            d={self.costs[i+off]:1 for i in members(M>>off)}
            if one(M):d[s]=1
            return d
        for M in enum(V):
            if M in (X,Y):continue
            # If its parity is one, need cost >= scale + 1.
            d=sumc(M)
            row(d,1)
            d[s]=d.get(s,0)-1
            d[sigma(M)]=-100
            row(d,-99)
        self.gen=gen={}
        self.blocks={}


        for t in range(n):
            for i in range(n):
                f=gen[i,t]=var(1 if t==0 else 0,0 if t+1==n else 1)
                if t==0:continue
                if t==n-1:
                    b=var(0,0)
                else:
                    j=(i+t)%n
                    U=(1<<(2*i))|(1<<(2*j+1))
                    options=[M for M in enum(V^U) if M>>off]
                    bit=int(i+t>=n)
                    b=var()
                    self.blocks[i,t]=b
                    imp={b:-1}
                    seedrow={f:1}
                    for M in options:
                        a=var()
                        imp[a]=1
                        z=sigma(M)
                        if bit:row({a:1,z:-1},r=0)
                        else:row({a:1,z:1},r=1)
                        d=sumc(M)
                        d[s]=d.get(s,0)-bit
                        # marked candidate must have same parity and cost below the path by 1
                        L=(bits(M>>off)*cap+1)*100+1
                        if variant=='A':
                            d[a]=L
                        else:
                            u=var()
                            row({u:1,a:-1},l=0)
                            d[u]=L
                            seedrow[u]=1
                        row(d,r=L-1)
                    row(imp,0,0)
                    if variant!='A':row(seedrow,1)
                for a in range(t):
                    for y in range(1,a+2) if variant=='C' else [a+1]:
                        v=gen[i,a];w=gen[(i+y)%n,t-y]
                        row({f:1,b:1,v:-1,w:-1},-1)
        enum.cache_clear()

    def run(self):
        h=self.h
        h.run()
        q=h.getModelStatus()
        if h.getInfo().primal_solution_status!=hp.SolutionStatus.kSolutionStatusFeasible:
            return h.modelStatusToString(q)
        x=h.getSolution().col_value
        E=[(a,b,int(round((x[self.costs[i]] if i in self.costs else c*x[self.scale])*100000))) for i,(a,b,c) in enumerate(self.E)]
        sig=(1<<(self.off-1))+sum(1<<i for i,v in self.labels.items() if x[v]>.5)
        A=Atlas(self.N,E,sig)
        assert set(M for c,M in A.true[0].values())=={self.X,self.Y}
        show(A)
        g=grid(A)[0]
        print('split possibilities',[splits(g,a,b)[0] for a,b in product2()])
        print('candidate',self.N,E,sig,flush=True)
        return A

def test(n,extra,r,seed,k,variant,seconds,sparse):
    rng=Random(seed)
    N=2*(n+extra)
    for rep in range(k):
        E=cycle(n,extra)
        seen={tuple(sorted((a,b))) for a,b,w in E}
        Q=[(a,b,0) for a,b in combinations(range(N),2) if (a,b) not in seen and (not sparse or (a-b)%2==0)]
        chosen=rng.sample(Q,min(r,len(Q)))
        A=Model(n,E+chosen,variant,seconds,seed)
        tag=A.run()
        print(n,extra,r,rep,tag,A.cols,flush=True)
        if type(tag)!=str:return
if __name__=='__main__':
    n,extra,r,seed,k=map(int,sys.argv[1:6])
    test(n,extra,r,seed,k,sys.argv[6],float(sys.argv[7]),int(sys.argv[8]))
