from phase_strand import *
import highspy as hs
from collections import Counter


def feasible(rows,n,label):
    h=hs.Highs()
    h.setOptionValue("output_flag",False)
    h.setOptionValue("threads",1)
    m=n*(n-1)//2
    inf=hs.kHighsInf
    for j in range(1+n+4*m):h.addCol(0,1 if not j else -inf,-1 if 1<=j<=n else inf,0,[],[])
    for row in rows:
        if not row or row==((0,1),):continue
        l=0
        A=Counter()
        for i,k in row:
            j=i-n-1
            l^=(1 if j<0 else label>>(j%2+2*(j//(2*m)))&1)
            A[i]+=k
        if l:A[0]-=1
        h.addRow(1,inf,len(A),list(A),list(A.values()))
    h.run()
    q=h.getModelStatus()
    if q==hs.HighsModelStatus.kOptimal:return h.getSolution().col_value
    assert q==hs.HighsModelStatus.kInfeasible,q


if __name__=="__main__":
    import sys
    for n in map(int,sys.argv[1:]):
        for b in [1,2,3,7]:
            for q,r in product(range(4),range(2)):
                S=list(sols(n,b,q,r))
                print(n,b,q,r,len(S),[label for label in range(0,16,2) if feasible(S,n,label)],flush=True)
