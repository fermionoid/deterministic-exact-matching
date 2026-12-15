from strong_wick import *
import numpy as np
def group_keys(W,n):
    for mask in range(W.D+1):
        if pc(mask)!=n:continue
        sub=W.D^mask
        u=sub
        while True:
            for r in range(2):yield (u,mask,r)
            if not u:break
            u=(u-1)&sub
def choices(W,key):
    u,mask,r=key
    for a,p in W.F:
        if a&~mask==u and a&(mask&-mask)==0:yield ((a,p),(a^mask,p^r))
def equations(W,m):
    rows=list(W.F)
    d=len(rows);edges=[t for t,p,w in W.E]
    for (v,p) in W.F:
        for t,b,w in W.E:
            if z.is_true(m.eval(W.edge[v,p,t])):
                yield (rows.index((v,p)),),(rows.index((v^t,p^b)),d+edges.index(t)),W.edge[v,p,t]
    for n in [4,6]:
        for key in group_keys(W,n):
            v=list(choices(W,key));C=[W.F[i]+W.F[j] for i,j in v]
            best=min(range(len(v)),key=lambda t:float(m.eval(C[t]).as_fraction()))
            for i in range(len(v)):
                if i!=best and z.is_true(m.eval(C[i]==C[best])):
                    yield tuple(rows.index(c) for c in v[i]),tuple(rows.index(c) for c in v[best]),C[i]==C[best]
def analyze(W,m,show=True):
    EQ=list(equations(W,m))
    rows=list(W.F)
    d=len(rows)
    N=d+len(W.E)
    R=np.zeros((len(EQ),N),dtype=int)
    for j,(a,b,k) in enumerate(EQ):
        R[j,list(a)]=1
        R[j,list(b)]=-1
    pi=np.array([p for v,p in rows]+[p for t,p,w in W.E])
    assert np.all((R@pi)%2==0)
    H={}
    for row in R:
        x=sum(1<<i for i,k in enumerate(row) if k)
        while x and x.bit_length()-1 in H:x^=H[x.bit_length()-1]
        if x:H[x.bit_length()-1]=x
    print('eq',len(EQ),'dim',N-np.linalg.matrix_rank(R),N-len(H),flush=True)
    U=np.linalg.svd(R,full_matrices=True)[2][np.linalg.matrix_rank(R):].T
    # enumerate all 0/1 vectors with compatible support for hidden edge, remove X,Y and F
    C=np.array([i for i,(v,p) in enumerate(rows) if v==W.D or v==p==0]+list(range(d,N)))
    H=U@np.linalg.svd(U[C,:],full_matrices=True)[2][np.linalg.matrix_rank(U[C,:]):].T
    pick=[]
    for i in range(d):
        if np.linalg.matrix_rank(H[pick+[i]],tol=1e-6)>len(pick):pick.append(i)
    print('hidden',len(pick))
    if len(pick)>21:return
    T=np.rint((2*H@np.linalg.inv(H[pick])).T).astype(np.int16)
    assert np.allclose(T,(2*H@np.linalg.inv(H[pick])).T)
    L=[]
    for o in range(0,1<<len(pick),1<<13):
        X=((np.arange(o,min(1<<len(pick),o+(1<<13)))[:,None]>>np.arange(len(pick)))&1).astype(np.int16)
        Y=X@T
        L.extend(Y[((Y==0)|(Y==2)).all(1)]//2)
    L=np.array(L)
    S=[W.D if not any(row[:d]) else W.D&__import__('functools').reduce(int.__and__,[v for (v,p),k in zip(rows,row) if k],W.D) for row in L]
    print('num',len(S),'term',[(i,sum(bool(s&1<<i) for s in S)-1) for i in range(6)])
    Q=[rows.index((((1<<6)-1)^(1<<(2*i))^(1<<((2*i+3)%6)),1)) for i in range(3)]
    if show:
        print('idx',Q)
        print([(i,'+'.join(map(str,bits(s))),str(row[Q]),row.sum()) for i,(row,s) in enumerate(zip(L,S)) if any(row[Q]) and s])
        for t in range(6):
            print('term',t,[i for i in Q if rows[i][0]>>t&1],[(i,tuple(j for j in Q if row[j])) for i,(row,s) in enumerate(zip(L,S)) if any(row[Q]) and s>>t&1])
    return L,S,Q,EQ
def instance():
    W=Strong(3,sign=True,track=True)
    W.all3();W.group(4);W.group(6)
    return W
if __name__=='__main__':
    W=instance()
    W.check(False,20000);m=W.S.model()
    analyze(W,m)
