from rectangles import *
from cycle_span import insert
import highspy as hs
import numpy as np
def price(L):
    v,g=reassign(L,True)
    if v is not None:return
    G=sorted(set(sum(g,[])))
    n=len(g)
    F=(1<<n)-1
    B={};I=[]
    for j in range(n):
        C=sum((x>>j & 1)<<k for k,x in enumerate(G+[F]))
        if insert(B,C):I.append(j)
    A=hs.Highs()
    A.setOptionValue("output_flag",False)
    A.setOptionValue("threads",1)
    c=A.addVariables(n,lb=-hs.kHighsInf)
    def weight(S):return sum(c[j] for j in bits(S))
    for s in G:A.addConstr(weight(s)>=0)
    for mask in range(1,1<<len(I)):
        if pc(mask)%2==0:continue
        z=sum(1<<I[j] for j in bits(mask))
        K=[s for s in G if pc(z&s)%2]
        if not K:return z,None
        T=[A.addConstr(weight(s)>=weight(F)+1) for s in K]
        A.run()
        if A.getModelStatus()==hs.HighsModelStatus.kOptimal:return z,A.getSolution().col_value
        for t in T[::-1]:A.removeConstr(t)
if __name__=='__main__':
    L=(((3, 13),), ((4, 11),), ((6, 10),), ((1, 5), (7, 9)), ((0, 2), (8, 12)))
    print(price(L))
