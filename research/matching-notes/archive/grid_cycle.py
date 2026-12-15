"""Force opposite-optimal X,Y to form a given cycle. Stress local geodesic intervals."""
from atlas_grid import *
from projective_atlas import allcovers
import highspy as hp
import sys

def cycle(n,add=0):
    return [(2*i,2*i+1,0) for i in range(n+add)]+[(2*i+1,(2*i+2)%(2*n),int(i==n-1)) for i in range(n)]

def fixed(n,q,rng,extra=0,sparse=False,nonzero=False):
    E=cycle(n,extra)
    m=len(E)
    V=2*(n+extra)
    seen={tuple(sorted([a,b])) for a,b,w in E}
    rest=[(a,b,0) for a,b in combinations(range(V),2) if (a,b) not in seen and (not sparse or (a-b)%2==0)]
    E+=rng.sample(rest,min(len(rest),q))
    sig=(1<<(m-1))+(rng.getrandbits(len(E)-m)<<m)
    P=allcovers(V,E)
    h=hp.Highs();h.setOptionValue('threads',1);h.setOptionValue('output_flag',False)
    for j in range(m,len(E)):
        h.addCol(rng.uniform(-1,2),-5000,5000,0,[],[])
    for M in P:
        if not M>>m:continue
        p=bits(M&sig)&1
        lower=p*1000+10-1000*(M>>(m-1)&1)
        J=list(members(M>>m))
        h.addRow(lower,hp.kHighsInf,len(J),J,[1]*len(J))
    h.run()
    if h.getModelStatus()!=hp.HighsModelStatus.kOptimal:return
    ws=h.getSolution().col_value
    out=[(a,b,c*1000000) for a,b,c in E[:m]]+[(a,b,round(ws[j]*1000)+rng.randint(-50,50)) for j,(a,b,c) in enumerate(E[m:])]
    if nonzero:
        U=0
        for M in P:U|=M
        sig2=0;out2=[]
        for j in members(U):
            if sig>>j&1:sig2|=1<<len(out2)
            out2.append(out[j])
        out=out2
        sig=sig2
    return V,out,sig

def scan(n,q,count,seed,extra=0,sparse=0,nonzero=1):
    rng=Random(seed)
    stats=Counter();warnings=0
    for j in range(count):
        h=fixed(n,q,rng,extra,sparse,nonzero)
        A=Atlas(*h)
        g=grid(A)[0]
        assert len(g)==n
        flags=tuple(reach(g,a,b) for a,b in product2())
        root=any(min(row)>=0 for row in g)
        col=any(min(g[(j-t)%len(g)][t] for t in range(len(g)))>=0 for j in range(len(g)))
        key=root,col,*flags
        stats[key]+=1
        if not (root or col) and stats[key]==1:
            show(A);print('no line',h,flush=True)
        if not flags[-1]:
            A.close(local=0,ideal=True,root_only=True)
            if A.missed(0):
                print('NO SLIDES',h,flush=True)
                break
            if warnings<3:
                print('NO GRID',h,flush=True)
                warnings+=1
        if j%500==0:print(n,q,j,stats,flush=True)
    print("finished",n,q,stats,flush=True)

if __name__=='__main__':
    scan(*map(int,sys.argv[1:]))
