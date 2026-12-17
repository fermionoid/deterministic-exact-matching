from six_petersen import *
def variants(A):
    U=[a for a,b in A]; V=[A[j-1][1] for j in range(3)] # U b, V a
    W=sum(1<<(a%5) for a in U)
    subes=[]
    for i in range(3):
        T=set([V[i],U[(i+1)%3]])
        om=list(range(0,5))
        H=[j for j,e in enumerate(E) if not set(e)&T and not W>>j&1]
        row=[]
        for J in combinations(H,4):
            if len(set(z for j in J for z in E[j]))==8:row.append(sum(1<<j for j in J))
        subes.append(row)
    for I in product(*subes):
        if I[0]|I[1]|I[2]==32767^W:
            yield I
def test(A,Q,show=False):
    # no parallel constraints on signs, an edge parallel only if it is actually the same original Y
    y=sum(1<<(a%5) for a,b in A)^31|7<<15
    t=(31<<5)|sum((pc(M&(31<<5))%2)<<(15+i) for i,M in enumerate(Q))
    row=enum(E+A)
    costs=hs.Highs();costs.setOptionValue('threads',1);costs.setOptionValue('output_flag',False)
    w=costs.addVariables(18,lb=-hs.kHighsInf)
    def c(x):return sum(w[i] for i in bits(x))
    for i in range(5):costs.addConstr(w[i]==0)
    costs.addConstr(c(y)>=1)
    for i,m in enumerate(Q):costs.addConstr(w[i+15]>=c(m)+1)
    for s in row:
        if s in (31,y):continue
        costs.addConstr(c(s)>=(pc(s&t)%2)*c(y))
    costs.run()
    if costs.getModelStatus()==hs.HighsModelStatus.kOptimal:
        if show:print(A,Q,t,costs.getSolution().col_value)
        return True
    return False
if __name__=='__main__':
    count=Counter()
    for A,h in patterns(3):
        if h>>15!=1:continue
        for Q in variants(A):
            q=test(A,Q)
            count[q]+=1
            if q and count[q]<4:test(A,Q,True)
    print(count)
