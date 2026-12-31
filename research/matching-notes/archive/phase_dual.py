from phase_hom import *
def ydata(n,q,r):
    S=[row for row in sols(n,3,q,r) if row and row[0][0]==0 and all(i<=n or i>=1+n+n*(n-1) for i,x in row)]
    D={}
    for row in S:
        s=[0]*(n*(n-1))
        A=[]
        for i,x in row:
            if i>n:s[i-n-1-n*(n-1)]=x
            elif i:A.append(i)
        if sum(map(abs,s)) and len(A)%2==0 and sum(map(abs,s))%4==0:D[tuple(s)]=A
    return D

def combi(n,q,r,show=False):
    D=ydata(n,q,r)
    if not D:return
    h=hs.Highs()
    h.setOptionValue('output_flag',False)
    h.setOptionValue('threads',1)
    h.setOptionValue('time_limit',4.0)
    for s in D:
        h.addCol(1,0,hs.kHighsInf,0,[],[])
        h.changeColIntegrality(h.getNumCol()-1,hs.HighsVarType.kInteger)
    for a in zip(*D):h.addRow(0,0,len(a),list(range(len(a))),a)
    h.addRow(1,hs.kHighsInf,len(D),list(range(len(D))),[int(bool(A)) for A in D.values()])
    h.run()
    q0=h.getModelStatus()
    if q0==hs.HighsModelStatus.kInfeasible:return
    assert q0==hs.HighsModelStatus.kOptimal
    M=list(map(round,h.getSolution().col_value))
    T=[(s,D[s]) for s,x in zip(D,M) for _ in range(x)]
    assert not any(sum(a) for a in zip(*(s for s,A in T)))
    if show:
        pairs=list(combinations(range(1,n+1),2))
        print(n,q,r,len(T))
        for s,A in T:
            print(''.join('+-'[s[2*i]<0]+str(u)+str(v)+' ' for i,(u,v) in enumerate(pairs) if s[i*2]),A)
    return T
if __name__=="__main__":
    for n in [4,5,6]:
        for q,r in product(range(2),range(2)):combi(n,q,r,True)
