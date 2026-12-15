from rect_price import *
from rect_graph import graph
from check_tree_cycle import all_pm
def checkflex(L,F,cross=(0,1)):
    n=len(L)*2
    P=(1<<n)-1
    G=range(n+4)
    E=[(i,(i+1)%n) for i in range(n)]
    U=[(n,n+1),(n+2,n+3),(L[0][0],n),(L[0][1],n+1),(L[1][0],n+2),(L[1][1],n+3)]+L[2:-1]
    extra=[(F[0],n+2*i+t) for i,t in enumerate(cross)]+[(F[1],n+2*i+1-t) for i,t in enumerate(cross)]
    U+=extra;E=E[:n]+U
    regs=[j for j,(x,y) in enumerate(U) if x>=n and y>=n]
    ix=[i for i in range(len(U)) if i not in regs]
    k=len(ix)
    ae=[tuple(sum(1<<ix.index(len(U)-j) for j in (4-i,2-i)) for i in range(2))]
    mask=(1<<k-4)-1
    formal=[mask|z for z in ae[0]]
    rows={sum(1<<ix.index(j-n) for j in M if j>=n and j-n not in regs) for w,p,M in all_pm(len(G),[(u,v,0,0) for u,v in E])}
    rows.discard(0)
    B={};I=[]
    for j in range(k):
        C=sum((x>>j & 1)<<k for k,x in enumerate(list(rows)+formal))
        if insert(B,C):I.append(j)
    print('rows',len(rows),'r',len(I),'U',U,'forms',formal)
    A=hs.Highs();A.setOptionValue('output_flag',False);A.setOptionValue('threads',1)
    c=A.addVariables(k,lb=-hs.kHighsInf)
    def weight(S):return sum(c[j] for j in bits(S))
    for s in rows:A.addConstr(weight(s)>=0)
    for mask in range(1,1<<len(I)):
        z=sum(1<<I[j] for j in bits(mask))
        if not all(pc(z&v)%2 for v in formal):continue
        K=[s for s in rows if pc(z&s)%2]
        if not K:return z,None
        T=[A.addConstr(weight(s)>=weight(h)+1) for s in K for h in formal]
        A.run()
        if A.getModelStatus()==hs.HighsModelStatus.kOptimal:return z,A.getSolution().col_value
        for t in T[::-1]:A.removeConstr(t)

if __name__=='__main__':
    F=(4,7)
    L=[(0,2),(9,11),(1,5),(3,13),(6,10),(8,12),F]
    for cross in product(range(2),repeat=2):print(cross,checkflex(L,F,cross))
