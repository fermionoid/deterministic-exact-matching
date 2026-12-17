from core_strand import *

def feasibility(S,n,L=None):
    h=hs.Highs()
    h.setOptionValue("output_flag",False)
    h.setOptionValue("threads",1)
    l=n*n
    m=l-n
    inf=hs.kHighsInf
    for j in range(1+n+2*l):h.addCol(0,1 if not j else -inf,-1 if 1<=j<=n else inf,0,[],[])
    for row in S:
        if not row or row==((0,1),):continue
        p=0
        A=Counter()
        for i,k in row:
            j=i-n-1
            if j<0:p^=1
            elif j<m:p^=2 if j%2 else 0
            elif j<l:pass
            elif j<l+m:p^=4<<(j-l)%2
            else:p^=16
            A[i]+=k
        if L is None or bin(p&L).count('1')%2:A[0]-=1
        elif L==0 and row[0][0]==0:continue
        h.addRow(1,inf,len(A),list(A),list(A.values()))
    h.run()
    q=h.getModelStatus()
    if q==hs.HighsModelStatus.kOptimal:return h.getSolution().col_value
    assert q==hs.HighsModelStatus.kInfeasible,q

if __name__=='__main__':
    import sys
    R={(b,q,r):list(range(1,32,2)) for b,q,r in product([1,2,3,7],range(8),range(4))}
    for n in map(int,sys.argv[1:]):
        for a in list(R):
            S=list(core(n,*a))
            R[a]=[L for L in R[a] if feasibility(S,n,L)]
            if not R[a]:del R[a]
        print(n,len(R),sum(len(x) for x in R.values()),Counter(a[0] for a in R),flush=True)
        print(list(R.items())[:4],flush=True)
