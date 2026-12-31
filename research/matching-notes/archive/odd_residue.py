"""Which residual cycles can appear in a least-price same-label shortcut?"""
from grid_cycle import *
from odd_holes import records

def pattern(n,k,M):
    # holes at a0,b_(k-1)
    E=cycle(n);Y=(1<<(2*n))-(1<<n)
    P=((1<<(k-1))-1)<<n | ((1<<n)-(1<<k))
    Q=((1<<(2*n))-1)^P
    edges={tuple(sorted((a,b))):i for i,(a,b,w) in enumerate(E)}
    V=0
    for a,b in M:
        a,b=sorted((a,b))
        if (a,b) not in edges:
            edges[a,b]=len(E);E.append((a,b,0))
        V|=1<<edges[a,b]
    D=[];R=V^Q
    while R:
        B=R&-R
        W=0
        while B:
            H=0
            for j in members(B):
                a,b,_=E[j]
                H|=1<<a|1<<b
            T=W|B
            B=sum(1<<j for j in members(R^T) if ((1<<E[j][0])|(1<<E[j][1]))&H)
            W=T
        R^=W
        if bits(W)%2==0:D.append(W)
    return E,V,D

def mincost(E,n,k,V,D,target=0,attempt=50,rng=None):
    off=2*n
    # f Y[n-1] not incident to any chord of V, left hole a0
    U=allcovers(2*n,E)
    # near matching by forcing extra artificial edge
    W=[M^(1<<len(E)) for M in allcovers(2*n,E+[(0,2*k-1,0)]) if M>>len(E)]
    assert V in W and not V>>(off-1)&1
    if rng is None:rng=Random(4)
    for index in range(min(1<<(len(E)-off-1),attempt)):
        label=index if attempt>=1<<(len(E)-off-1) else rng.getrandbits(len(E)-off-1)
        if bits(label)%2:label|=1<<(len(E)-off-1)
        sig=(1<<(off-1))|(label<<off)
        if bits(sig&V)%2:continue
        if target==0 and len(D)==1 and bits(D[0]&sig)%2:continue
        h=hp.Highs()
        h.setOptionValue('threads',1);h.setOptionValue('output_flag',False)
        for i in range(off,len(E)):h.addCol(0,-1000,1000,0,[],[])
        h.addCol(1,1,1000,0,[],[])
        def row(a,b=0,r=0):
            cols=[i-off for i in members((a^b)&~((1<<off)-1))]
            val=[1 if a>>(i+off)&1 else -1 for i in cols]
            if r:val.append(r);cols.append(len(E)-off)
            h.addRow(1,hp.kHighsInf,len(cols),cols,val)
        for M in U:
            if M>>off:
                row(M,0,(M>>(off-1)&1)-bits(M&sig)%2)
        for M in W:
            if M!=V and bits(M&sig)%2==0:row(M,V)
        h.run()
        if h.getModelStatus()!=hp.HighsModelStatus.kOptimal:continue
        c=h.getSolution().col_value
        E2=E[:off-1]+[(2*n-1,0,round(c[-1]*100))]+[(a,b,round(w*100)) for (a,b,_),w in zip(E[off:],c)]
        A=Atlas(2*n,E2,sig)
        assert A.true[0][0][1]==(1<<n)-1 and A.true[0][1][1]==(1<<(2*n))-(1<<n)
        assert A.true[1|(1<<(2*k-1))][0][1]==V
        return (2*n,E2,sig),list(records(A))
def run(seed=32954):
    rng=Random(seed);stats=Counter();done=set()
    for n in range(5,14):
        for _ in range(5000):
            k=rng.randrange(2,n)
            pts=[i for i in range(1,2*n) if i!=2*k-1]
            rng.shuffle(pts);M=list(zip(pts[::2],pts[1::2]))
            E,V,D=pattern(n,k,M)
            if not D:continue
            a=min(2,len(D))
            if a in done:continue
            if not all(any(w>>i&1 for i in range(k)) and any(w>>(n+i)&1 for i in range(k,n-1)) for w in D):continue
            U=allcovers(2*n,E)
            if any(V>>2*n==J>>2*n for J in U):continue
            stats['patterns',a]+=1
            r=mincost(E,n,k,V,D,rng=rng,attempt=9)
            if r:
                print('possible',n,k,a,bin(V),D,r[0],r[1][:4],flush=True);done.add(a)
            if len(done)==2:return
        print(n,stats,flush=True)
if __name__=='__main__':run()
