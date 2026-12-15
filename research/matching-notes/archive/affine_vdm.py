"""Small exact tests of shifted Vandermonde assignments."""
from itertools import permutations, combinations
from math import prod
from functools import lru_cache
import highspy as hp
def gen(n,A=None,B=None):
    A=A or tuple(range(n));B=B or tuple(range(n))
    powpoly={}
    for x in A:
        q=[1]
        for j in range(max(B)+1):
            powpoly[x,j]=q
            q=[x*a+b for a,b in zip(q+[0],[0]+q)]
    def mul(x,y):
        c=[0]*(len(x)+len(y)-1)
        for i,a in enumerate(x):
            for j,b in enumerate(y):c[i+j]+=a*b
        return c
    for p in permutations(B):
        sign=(-1)**sum(i>j for i,j in combinations(p,2))
        L=[sign]
        for x,j in zip(A,p):L=mul(L,powpoly[x,j])
        yield p,L
def LP(n,A=None,B=None,integer=False):
    h=hp.Highs();h.setOptionValue('threads',1);h.setOptionValue('output_flag',False)
    P=list(gen(n,A,B))
    s=len(P[0][1])
    for j in range(len(P)):
        h.addCol(1,0,1,0,[],[])
        if integer:h.changeColIntegrality(j,hp.HighsVarType.kInteger)
    Z=list(range(len(P)))
    h.addRow(1,hp.kHighsInf,len(Z),Z,[1]*len(Z))
    for v in zip(*(x for p,x in P)):
        y=max(map(abs,v))
        if not y:continue
        h.addRow(0,0,len(Z),Z,[x/y for x in v])
    h.setOptionValue('time_limit',10.)
    h.run()
    print(n,integer,h.modelStatusToString(h.getModelStatus()),h.getObjectiveValue(),flush=True)
    if h.getModelStatus()==hp.HighsModelStatus.kOptimal:
        V=h.getSolution().col_value
        print([(p,round(e,4)) for e,(p,x) in zip(V,P) if e>1e-7][:26])
        if integer:
            L=[x for e,(p,x) in zip(V,P) if e>.5]
            print("check",list(map(sum,zip(*L))))
            return [p for e,(p,x) in zip(V,P) if e>.5]
if __name__=="__main__":
    for i in range(2,7):LP(i)
    for i in range(3,7):LP(i,integer=True)
