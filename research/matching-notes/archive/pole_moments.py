"""Find a two-parameter failure by matching two quartic sums in integers."""
from itertools import combinations
from random import Random
import numpy as np
from flint import fmpz_mat

def quartic(a,b,c,d):
    u=a+b;v=c+d;w=a*b;s=c*d
    return w*s,-w*v-u*s,w+s+u*v,-u-v
def block(p,r,s,t, step=1):
    a=quartic(p,p+step,r+step,s+step)
    b=quartic(-t,-t+step,-s+step,-r+step)
    return [i+j for i,j in zip(a,b)]
def target(sm,step=1):
    pp=[p for p,q in sm]+[-q for p,q in sm]
    return [sum(c) for c in zip(*(quartic(p,p+step,r,r+step) for p,r in combinations(pp,2)))]
def design(n=16,h=.012,distant=3):
    m=n*(n-1)//4
    x=np.arange(1,n,2,dtype=float)
    y=np.r_[np.arange(1,m-distant+1,dtype=float)*(.054 if n==32 else .068),float(n)+np.arange(distant)*.4]
    w=h/2
    small=[(i-w,i+w) for i in x]
    T=np.array(target(small,0)[:3])
    def f(y):
        p=y-h;t=y+h
        return np.array(block(p,y-h*.4,y+h*.4,t,0)[:3]).sum(axis=1)-T
    for rep in range(20):
        if abs(f(y)).max()<1e-8:break
        idx=[0,2]
        a=np.exp(-((y[:,None]-x[None,:])/.1)**2).sum(axis=1)
        g=(y[:,None]-x[None,:])*(np.exp(-((y[:,None]-x[None,:])/.1)**2))
        y+=g.sum(axis=1)*.005
        if rep>10:
            g=0
        A=np.eye(len(y))
        J=np.array([(f(y+1e-6*r)[idx]-f(y-1e-6*r)[idx])/2e-6 for r in A]).T
        y+=np.linalg.lstsq(J,-f(y)[idx],rcond=None)[0]
    return x,y,f(y)
from functools import lru_cache
@lru_cache(None)
def design2(n,h,distant,seed):
    x,y,v=design(n,h,distant)
    T=np.array(target([(i-h/2,i+h/2) for i in x],0))
    def f(y):return np.array(block(y-h,y-.4*h,y+.4*h,y+h,0)).sum(axis=1)-T
    for _ in range(20):
        z=np.sort(np.r_[x,y])
        # Simple repulsion plus a Newton correction.
        d=y[:,None]-z[None,:]
        if _<15:
            y+=np.sum(np.sign(d)*np.maximum(0,3.4*h-abs(d)),axis=1)*.44
        J=np.array([8*y**3-4*(1+.4**2)*h**2*y,24*y])
        y+=np.linalg.lstsq(J,-f(y)[[0,2]],rcond=None)[0]
    assert min(np.diff(sorted(np.r_[x,y])))>2.02*h and y.min()>h*1.1
    return x,y
def prepare(n=16,h=.008,distant=3,H=10**6,seed=4):
    rng=Random(seed)
    x,y=design2(n,h,distant,0)
    m=len(y)
    even=lambda v:2*round(v*H/2)
    sm=[(even(i-h/2)+rng.randrange(-5,6)*2,even(i+h/2)+rng.randrange(-5,6)*2) for i in x]
    b=[]
    for v in y:
        a=[even(j)+2*rng.randrange(-6,7) for j in [v-h,v-.4*h,v+.4*h,v+h]]
        b.append(a)
    rem=(n-1)*sum(q-p for p,q in sm)-sum(t-p-1 for p,r,s,t in b)
    # RHS first moments include the mirrored small copies.
    for i in range(m):
        z=2*round(rem/2/(m-i))
        b[i][3]+=z
        rem-=z
    assert rem==0
    # Change widths of the large blocks. Retain the sum and the
    # first two even moments to high precision.
    C=np.array([sum(z)/4 for z in b])/H
    W=np.array([rng.uniform(-.31,.31) for z in C])
    A=np.array([np.ones(len(y)),C*C])
    W-=A.T@np.linalg.solve(A@A.T,A@W)
    for j,w in enumerate(W):
        extra=2*round(w*h*H/2)
        b[j][3]+=extra
        b[j][0]-=extra
    T=np.array(target(sm),dtype=float)/np.array([H**4,H**3,H**2,H],float)
    p,r,s,t=np.array(b,dtype=float).T/H
    def f(y,v):
        return np.array(block(p+y-v,r+y,s+y,t+y+v,1/H)).sum(axis=1)-T
    y0=np.zeros(len(C))
    a=np.array([y0,y0])
    for _ in range(3):
        J=np.array([np.r_[8*C**3,y0],np.r_[y0,12*C*C],np.r_[24*C,y0],np.r_[y0,4+0*C]])
        a+=np.linalg.lstsq(J,-f(*a),rcond=None)[0].reshape(a.shape)
    for j,(u,v) in enumerate(a.T):
        for i,q in enumerate((u-v,u,u,u+v)):b[j][i]+=2*round(q*H/2)
    rem=(n-1)*sum(q-p for p,q in sm)-sum(t-p-1 for p,r,s,t in b)
    for j in rng.sample(range(m),abs(rem//2)):
        b[j][3]+=2 if rem>0 else -2
    # Small paired exchanges to improve rounding of the cubic moment.
    for _ in range(4):
        need=target(sm)[1]-sum(block(*z)[1] for z in b)
        pos=[];neg=[]
        for j,(p,r,s,t) in enumerate(b):
            a=block(p,r,s,t)[1]
            pos.append(block(p,r,s,t+2)[1]-a)
            neg.append(block(p,r,s,t-2)[1]-a)
        g=np.abs(np.array(pos)[:,None]+np.array(neg)[None,:]-need)
        np.fill_diagonal(g,abs(need)+1)
        i,j=np.unravel_index(g.argmin(),g.shape)
        if g[i,j]>=abs(need):break
        b[i][3]+=2
        b[j][3]-=2
    return sm,b
def fit(sm,b,H,verbose=False):
    T=target(sm)
    err=[i-sum(r) for i,r in zip(T,zip(*(block(*a) for a in b)))]
    assert err[3]==0
    err=err[:3]
    mat=[[u-v for u,v in zip(block(p,r+2,s,t),block(p,r,s,t))][:3] for p,r,s,t in b]
    if verbose:
        print('err',err)
    n=len(b)
    idx=sorted(set(np.linspace(0,n-1,min(55,n)).astype(int))|set(range(max(0,n-15),n)))
    mat=[mat[i] for i in idx]
    n=len(mat)
    # Compute the image index first.
    D=fmpz_mat(mat).hnf()
    e=[int(i) for i in err]
    for i in range(3):
        if e[i]%int(D[i,i]):return ('bad index',i,int(D[i,i]),e[i]%int(D[i,i]))
        q=e[i]//int(D[i,i])
        e=[j-q*int(D[i,k]) for k,j in enumerate(e)]
    if H==0: return ("ok",)
    scales=[H**5,H**5,H**5]
    cost=max(30,H//500)
    eye=lambda j:[1*(i==j) for i in range(n)]
    G=fmpz_mat([eye(j)+[0]+[r*l for r,l in zip(row,scales)] for j,row in enumerate(mat)]+[[0]*n+[cost]+[-r*l for r,l in zip(err,scales)]])
    L=G.lll()
    for row in L.tolist():
        c=list(map(int,row))
        if abs(c[n])==cost and c[-3:]==[0]*3:
            v=[(c[n]//cost)*t for t in c[:n]]
            for i,w in zip(idx,v):b[i][1]+=2*w
            assert target(sm)==list(map(sum,zip(*(block(*a) for a in b))))
            return ('maxshift',max(map(abs,v)),sum(k*k for k in v))
    return ('no short vector',)
def verify_layout(sm,b):
    rows=sorted([p for p in sm]+[tuple(a) for a in b])
    assert all(v%2==0 for a in rows for v in a)
    gaps=[v-u for a in rows for u,v in zip(a,a[1:])]+[v[0]-u[-1] for u,v in zip(rows,rows[1:])]+[2*rows[0][0]]
    return min(gaps),max(a[-1] for a in rows)
if __name__=="__main__":
    from pathlib import Path
    import json
    data=json.loads(Path(__file__).with_name("pole_moments.json").read_text())
    sm,b=prepare(32,data["h"],data["d"],data["H"],data["seed"])
    print(fit(sm,b,data["H"]),verify_layout(sm,b))
    print("same certificate",list(map(list,sm))==data["pairs"] and b==data["quads"])
    # Floating point and lattice reduction may choose a different short vector.
    # Only the integer verifier pole_certificate.py is used by the proof.
