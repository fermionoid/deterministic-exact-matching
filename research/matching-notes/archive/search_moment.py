"""Numerical separation of the positive semidefinite matching moment conditions."""
import numpy as np
from solve_suppressed import word_counter
from solve_hole_ray import Orbit,cyclic,null,primitive
from collections import Counter
import highspy as hp
import sys,time

class Cut:
    def __init__(self,m,red,wrong, *, blue=(0,2),t=None,exact=False,seconds=15):
        n,E,key=cyclic(m,blue,red)
        self.m=m
        self.E=E
        self.D=D=len(blue)+len(red)
        self.Q=Q=Orbit(n,E,key,seconds=seconds,mode="wrong" if wrong else "correct")
        self.h=h=Q.h
        self.roots={s:i for (U,s),i in Q.var.items() if U==Q.root}
        self.fixed={}
        self.cuts=[]
        self.wrong=wrong
        if wrong:
            h.addRow(1000,1000,len(self.roots),list(self.roots.values()),[1]*len(self.roots))
        else:
            if t is None:t=2*(m//4)
            self.t=t
            h.changeColBounds(self.roots[t],0,0)
            W=word_counter(m,E) if exact else None
            for (u,d),j in Q.var.items():
                if d in Q.meta[u]:
                    if exact:
                        val=W(u)[d]
                        assert val
                        h.changeColBounds(j,val,val)
                    else:val=1
                    self.fixed[j]=val
        # (a,b,j) is the entry for offset a at row zero and offset b at row j.
        pieces=[]
        for a,(u,v,c) in enumerate(E[:D]):
            for b in range(D):
                for j in range(m):
                    i=j*D+b
                    x,y,w=E[i]
                    U=frozenset((u,v,x,y))
                    if i==a:pieces.append((Q.canon(U),c))
                    elif len(U)==4:pieces.append((Q.canon(U),c+w))
                    else:pieces.append((None,0))
        self.indices={s:np.array([Q.var.get((u,s-c),-1) for u,c in pieces],dtype=int).reshape(D,D,m) for s in self.roots}
        self.ff=np.exp(2j*np.pi*np.arange(m)[:,None]*np.arange(m//2+1)/m)
        self.freq=np.exp(-1j*np.pi*np.array([v-m for u,v,c in E[:D]])[:,None]*np.arange(m//2+1)/m)
        self.freq=self.freq.T
        self.P={}
        for s in self.roots:
            A=np.zeros((2*m+1,len(E)))
            for i,(u,v,c) in enumerate(E):
                A[u,i]=A[v,i]=1
                A[-1,i]=c
            d=np.ones(2*m+1);d[-1]=s
            A=A-d[:,None]/m
            self.P[s]=np.eye(len(E))-np.linalg.pinv(A)@A

    def form(self,s,v):
        d=Counter()
        W=v.reshape(self.m,self.D).astype(int)
        B=np.stack([W.T@np.roll(W,-j,axis=0) for j in range(self.m)],axis=2)
        for i,c in zip(self.indices[s].flat,B.flat):
            if i>=0 and c:d[int(i)]+=int(c)
        return {i:c for i,c in d.items() if c}

    def separate(self,x,margin_request=0.0,fine=False):
        D,m=self.D,self.m
        cuts=[]
        diags=[]
        for s,j in self.roots.items():
            margin=margin_request if self.wrong or 1<s<self.m-2 else 0
            if x[j]<=1e-7:continue
            H=x[self.indices[s]]/x[j]
            if margin:
                H=H-margin*self.P[s][:D].reshape(D,m,D).transpose(0,2,1)
            C=np.einsum('abj,jl->lab',H,self.ff)
            # Conjugate the symbol by a diagonal unitary. Symmetry makes the result real.
            F=C*self.freq[:,:,None]*self.freq[:,None,:].conj()
            if np.max(abs(F.imag))>1e-7:raise ValueError(np.max(abs(F.imag)))
            vals,U=np.linalg.eigh(F.real)
            diags.append((s,vals.min()))
            for l,p in zip(*np.nonzero(vals<(-2e-9 if fine else -2e-6))):
                mode=self.freq[l].conj()*U[l,:,p]
                Z=(self.ff[:,l:l+1]*mode[None,:]).ravel()
                z=Z.real if np.linalg.norm(Z.real)>=np.linalg.norm(Z.imag) else Z.imag
                z=z/max(abs(z))
                for r in [1,2,4,10,40,200,1000,5000,40000]:
                    w=np.rint(z*r).astype(int)
                    d=self.form(s,w)
                    dot=sum(c*x[i] for i,c in d.items())/x[j]
                    g=w@self.P[s]@w
                    dot-=margin*g
                    if dot<0 and (r==40000 or dot< -0.18*abs(vals[l,p])*sum(w*w) or r>=200):
                        if margin:
                            d={i:c*10000 for i,c in d.items()}
                            d[j]=d.get(j,0)-round(margin*g*10000)
                        cuts.append((s,primitive(d)))
                        break
        return cuts,diags

    def run(self,steps=30,margin=0.0,debug=True):
        h=self.h
        for i in range(steps):
            h.run()
            q=h.getModelStatus()
            if q!=hp.HighsModelStatus.kOptimal:
                print("status",h.modelStatusToString(q),i,len(self.cuts),flush=True)
                return
            self.x=x=np.array(list(h.getSolution().col_value)+[0.])
            cuts,diag=self.separate(x,margin,True)
            if debug or i%10==0 or not cuts:
                print("step",i,"roots",' '.join('%d:%.3g'%(s,x[j]) for s,j in self.roots.items() if x[j]>1e-6),
                      "violations",len(cuts),"min",min((v for s,v in diag),default=0),flush=True)
            if not cuts:return x
            for s,d in cuts:
                self.cuts.append(d)
                a=max(abs(q) for q in d.values())
                h.addRow(0,hp.kHighsInf,len(d),list(d),[100*q/a for q in d.values()])

if __name__=="__main__":
    m,r,wrong,steps=map(int,sys.argv[1:5])
    A=Cut(m,[1,r],bool(wrong),exact=(len(sys.argv)>5 and sys.argv[5]=="exact"),seconds=35)
    A.run(steps)
