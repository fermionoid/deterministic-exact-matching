"""Small test using all PMs. Numerical detection only."""
import highspy as hp
from itertools import combinations
import random
def enumerate_pm(n,E):
    A=[[] for _ in range(n)]
    for u,v in E:
        A[u].append(v);A[v].append(u)
    def gen(U):
        if U==0:
            yield frozenset();return
        i=(U&-U).bit_length()-1
        for j in A[i]:
            if U>>j&1:
                for P in gen(U^(1<<i)^(1<<j)):
                    yield P|{(i,j)}
    return list(gen((1<<n)-1))

def sep(X,Y,c,PM,onlycheap=False,verbose=False):
    g=c(Y)
    F=list(Y-X)
    X=sorted(X)
    ind={v:i for i,e in enumerate(X) for v in e}
    def comp(x,C):
        a,b=(ind[v] for v in x)
        return ((C>>a)^(C>>b))&1
    for e,f in combinations(F,2):
        if ind[e[0]]==ind[f[0]]:continue
        P=[M for M in PM if e in M and f in M and (not onlycheap or c(M)<g-1e-6)]
        if not P or all(c(M)>=g-1e-6 for M in P):return (e,f,'cost')
        h=hp.Highs();h.silent()
        for M in P:
            h.addCol(float(c(M)-g),0,1,0,[],[])
        h.addRow(1,1,len(P),list(range(len(P))),[1]*len(P))
        for C in range(1<<len(X)):
            if not(C>>ind[e[0]]&1) or C>>ind[f[0]]&1:continue
            v=[sum(comp(x,C) for x in M)-2 for M in P]
            if min(v)>=0:continue
            if max(v)<0 or all(a<0 or c(M)>=g-1e-6 for a,M in zip(v,P)) and max(v)==0:return(e,f,C)
            h.addRow(0,hp.kHighsInf,len(v),list(range(len(v))),v)
        h.run()
        if h.getModelStatus()!=hp.HighsModelStatus.kOptimal or h.getObjectiveValue()>=-1e-6:return (e,f,None)
        if verbose:print(e,f,[(round(q,4),c(M),M) for M,q in zip(P,h.getSolution().col_value) if q>1e-8])
    return None

def trial(n,ns,dens,bip=False,seed=99):
    R=random.Random(seed)
    X=frozenset((2*i,2*i+1) for i in range(n))
    Y=frozenset((2*i+1,2*i+2) if i<n-1 else (0,2*n-1) for i in range(n))
    num=0
    for it in range(ns):
        E={e:1 for e in X|Y}
        for i,j in combinations(range(2*n),2):
            if (i,j) not in E and (not bip or (i^j)&1) and R.random()<dens:
                E[i,j]=1
        PM=enumerate_pm(2*n,E)
        I={e:1<<i for i,e in enumerate(E)}
        for rep in range(10):
            for e in E:E[e]=R.randrange(50000)
            c=lambda M:sum(E[e] for e in M)
            PM.sort(key=c)
            basis={}
            Q=PM[0]
            for j,M in enumerate(PM[:100]):
                z=sum(I[e] for e in M)
                while z and z.bit_length() in basis:z^=basis[z.bit_length()]
                if not z:continue
                basis[z.bit_length()]=z
                if len(M-Q)<3 or any(not any(e in P and f in P for P in PM[:j]) for e,f in combinations(M-Q,2)):continue
                num+=1
                if not sep(Q,M,c,PM):
                    print('found',n,it,rep,j,Q,M,E,flush=True)
                    return
    print('passed',n,ns,dens,bip,num,flush=True)
if __name__=='__main__':
    for n,d in [(5,.45),(6,.4),(7,.3),(8,.22)]:trial(n,250,d)
