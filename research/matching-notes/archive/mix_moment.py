"""Search for rational moment counterexamples. Floating-point stage only."""
from search_moment import *
import sys

def attempt(m,r,wrong,lo,hi,margin=0.0,allowed=None):
    A=Cut(m,[1,r],bool(wrong),exact=True)
    h=A.h
    if wrong:
        for (u,t),j in A.Q.var.items():h.changeColBounds(j,0,2000)
    if allowed is not None:
        for s,j in A.roots.items():
            if s not in allowed:h.changeColBounds(j,0,0)
    A.samples=[]
    for i in range(hi):
        h.run()
        if h.getModelStatus()!=hp.HighsModelStatus.kOptimal:
            print(h.modelStatusToString(h.getModelStatus()),flush=True)
            return
        x=np.array(list(h.getSolution().col_value)+[0.])
        if i>=lo:A.samples.append(x)
        cuts,diag=A.separate(x,margin,True)
        if i>=lo:
            y=np.mean(A.samples,axis=0)
            vio,tags=A.separate(y,0,True)
            print(i,len(cuts),np.count_nonzero(y>1e-6),len(vio),' '.join('%d:%.5g'%(s,v) for s,v in tags if v<-1e-8),flush=True)
            if not vio and i>=lo+3:break
        if not cuts:break
        for s,d in cuts:
            A.cuts.append(d)
            a=max(abs(q) for q in d.values())
            h.addRow(0,hp.kHighsInf,len(d),list(d),[100*q/a for q in d.values()])
    if not A.samples:return
    A.y=y
    for s,j in A.roots.items():
        if y[j]<=1e-7:continue
        D,m=A.D,A.m
        H=y[A.indices[s]]/y[j]
        C=np.einsum('abj,jl->lab',H,A.ff)
        eigs=np.linalg.eigvalsh(C)
        print(s,round(y[j],5),np.sum(eigs>1e-7),np.sum(eigs<-1e-7),min(eigs[eigs>1e-7]),'min',eigs.min(),flush=True)
    return A

if __name__=="__main__":
    attempt(*map(int,sys.argv[1:6]),*map(float,sys.argv[6:]))
