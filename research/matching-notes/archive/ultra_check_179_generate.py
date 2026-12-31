"""Optional search of fresh integer/rational certificates. Install highspy and numpy.
Run with argument 'small' or 'pins'. Lines go to stdout.
Use ultra_check_179_verify.py to check the supplied certificates with standard Python alone.
"""
import math,sys
from fractions import Fraction as F
import highspy as hs
import numpy as np
from ultra_check_179_verify import checkroot, physical

def lift(K,E,o):
    n=K-1;r=K//2
    seq=[(o+(1-2*(o%2))*i)%(2*K) for i in range(1,2*K)]
    R=[(v,s) for v in seq[1:-1] for s in range(K+1)]+[(seq[0],K),(seq[-1],0),(o,r)]
    W=[(v,t) for v in seq for t in range(K)]
    assert len(R)==len(W)==K*(2*K-1)
    Ri={x:i for i,x in enumerate(R)}
    Wi={x:i for i,x in enumerate(W)}
    paths={frozenset(x) for x in zip(seq,seq[1:])}
    p=[i for i,(a,b,c) in enumerate(E) if frozenset((a,b)) in paths]
    arcs=[]
    for k,(a,b,c) in enumerate(E):
        for v,w in ((a,b),(b,a)):
            for t in range(K):
                i=Ri.get((v,t+c));j=Wi.get((w,t))
                if i is not None and j is not None:arcs.append((i,j,k))
    return R,W,p,arcs
def place(K,E,o,x,integer=2,lim=3):
    H=hs.Highs();H.setOptionValue('output_flag',False); H.setOptionValue('threads',1)
    H.setOptionValue('time_limit',float(lim))
    R,W,P,Z=lift(K,E,o)
    pr=set(P)
    Z=[(i,j,k) for i,j,k in Z if k in pr or x[k]]
    eq=[[] for r in range(len(R)+len(W)+len(E))]
    ind=[]
    for t,(i,j,k) in enumerate(Z):
        eq[i].append(t)
        eq[j+len(R)].append(t)
        if k not in pr:
            eq[k+len(R)+len(W)].append(t)
            ind.append(t)
    den=integer if integer else 2
    rhs=[den]*(len(R)+len(W))+[int(x[k]*den) if k not in pr else 0 for k in range(len(E))]
    starts=[0];idx=[]
    for row in eq:idx+=row;starts.append(len(idx))
    H.addVars(len(Z),np.zeros(len(Z)),np.full(len(Z),den))
    H.addRows(len(rhs),rhs,rhs,len(idx),starts,idx,np.ones(len(idx)))
    if integer:
        H.changeColsIntegrality(len(ind),np.array(ind,dtype=np.int32),np.ones(len(ind),dtype=np.uint8))
    H.run()
    if H.getModelStatus()==hs.HighsModelStatus.kInfeasible:return False
    if H.getModelStatus()!=hs.HighsModelStatus.kOptimal:return None
    out=[]
    values=H.getSolution().col_value
    for h in ind:
        if values[h]<1e-8:continue
        i,j,k=Z[h]
        s=(W[j][1]+1)*(1 if R[i][0]==E[k][0] else -1)
        out.append((k,s,F(values[h]).limit_denominator(1000000)))
    l=math.lcm(*(z.denominator for a,b,z in out))
    form=[(a,b,int(l*z)) for a,b,z in out]
    den*=l
    checkroot(K,E,o,den,[int(z*den) for z in x],form)
    return den,form
def findhalf(K,A,B,o,den=2):
    E=physical(K,A,B)
    H=hs.Highs()
    H.setOptionValue('output_flag',False); H.setOptionValue('threads',1)
    R,W,P,Z=lift(K,E,o)
    eq=[[] for r in range(len(R)+len(W)+len(E))]
    for t,(i,j,k) in enumerate(Z):
        eq[i].append(t)
        eq[j+len(R)].append(t)
        eq[k+len(R)+len(W)].append(t)
    rhs=[den]*(len(R)+len(W))+[den*K*(k in P)+(den//2)*(not K<=k<2*K) for k in range(len(E))]
    starts=[0];idx=[]
    for row in eq:idx+=row;starts.append(len(idx))
    H.addVars(len(Z),np.zeros(len(Z)),np.full(len(Z),den))
    H.addRows(len(rhs),rhs,rhs,len(idx),starts,idx,np.ones(len(idx)))
    H.changeColsIntegrality(len(Z),np.arange(len(Z),dtype=np.int32),np.ones(len(Z),dtype=np.uint8))
    H.run()
    if H.getModelStatus()==hs.HighsModelStatus.kInfeasible:return None
    assert H.getModelStatus()==hs.HighsModelStatus.kOptimal,H.getModelStatus()
    mat=[[] for _ in range(K)]
    for (i,j,k),v in zip(Z,H.getSolution().col_value):
        if k>=2*K and v>1e-9:
            a,b,c=E[k]
            mat[k-2*K]+=[R[i][1]*(1 if R[i][0]==a else -1)]*round(v)
    assert all(len(row)==den//2 for row in mat)
    return list(zip(*mat))

def small():
    K=12
    A=((0,10),(1,9),(2,5),(3,11),(4,6),(7,8))
    B=((0,4),(1,3),(2,11),(5,6),(7,10),(8,9))
    E=physical(K,A,B)
    for o in range(24):
        codes,=findhalf(K,A,B,o)
        out=[(24+i,z,1) for i,z in enumerate(codes)]
        out.append((o//2,(-1 if o%2 else 1)*7,1))
        checkroot(K,E,o,2,[1]*12+[0]*12+[1]*12,out)
        print(*codes,flush=True)

def pins():
    P=([(0,1),(2,3)],[(0,3),(1,2)])
    Q=([(0,1),(2,5),(3,6),(4,7)],[(0,3),(1,2),(4,5),(6,7)])
    A=[];B=[];block=[];K=0
    for i,(a,b) in enumerate([P,Q]*3):
        A.extend((K+x,K+y) for x,y in a)
        B.extend((K+x,K+y) for x,y in b)
        K+=2*len(a)
        block.extend([i]*(2*len(a)))
    E=physical(K,A,B)
    for m,on in enumerate([[0,.5,1,.5,.5,.5],[.5,0,.5,1,.5,.5]]):
        x=[1-on[block[i]] for i in range(K)]+[0]*K+[on[block[i]] for i,j in A+B]
        for o in range(2*K):
            den,out=place(K,E,o,x,0,60)
            print(m,o,den,*(v for a in out for v in a),flush=True)

if __name__=='__main__':
    {'small':small, 'pins':pins}[sys.argv[1]]()
