"""Search for small exceptional supports at high interior rank."""
from rare_holes import *

def bscore(F,inside,typ=0):
    b=None
    for t in range(1,max(f.bit_length() for f in F)-1):
        T=1<<t
        k=sum(bool(f&T) for f in F)
        if not k:continue
        rank,spread,index=max(((min(pc(f%(1<<t)),pc(f>>(t+1))),
                                      min(t+1-(f&-f).bit_length(),f.bit_length()-1-t),i)
                                     for i,f in enumerate(F) if not inside or f&T))
        score=[rank-(k-1), spread-(k-1), rank-2*(k-1), rank*2//k][typ]
        sz=sum(pc(f) for f in F)
        value=score+rank*.038+spread*.011+1/(5*k)+sz*.001
        n=(value,rank,k,t,spread,index)
        if b is None or b<n:b=n
    return b

def run(n,steps,repeats,seed,inside,typ=0):
    from math import exp
    rng=Random(seed)
    best0={}
    edges=list(combinations(range(n),2))
    for r in range(repeats):
        E={(i,j):rng.randrange(2) for i,j in edges if (j-i in [1,n-1] or rng.random()<.4/n)}
        f=profile(n,[(*e,c) for e,c in E.items()])
        x=bscore(f,inside,typ)
        for q in range(steps):
            R=E.copy()
            for _ in range(rng.choice([1,1,2,3])):
                if rng.random()<.65 and R:
                    e=rng.choice(list(R))
                    if rng.random()<.55:R.pop(e)
                    else:R[e]^=1
                else:R[rng.choice(edges)]=rng.randrange(2)
            A=[(*e,c) for e,c in R.items()]
            F=profile(n,A)
            if not F:continue
            y=bscore(F,inside,typ)
            if not y:continue
            value,rank,k,t,s,i=y
            if best0.get(k,(-1,-1))<(rank,s):
                best0[k]=(rank,s)
                if rank>=k-1 and rank>0 and (k<=4 or rank>=k):
                    print('record',inside,typ,n,r,q,y,F,A,flush=True)
                if rank>=k-1+int(not inside)+1:
                    print('violation',inside,typ,n,r,q,y,F,A,flush=True)
                    return
            temp=.48*(.02+1-q/steps)
            if not x or y[0]>=x[0] or rng.random()<exp((y[0]-x[0])/temp):
                E=R
                x=y
    print(n,inside,typ,best0,flush=True)
if __name__=='__main__':
    for nn in (13,17,21,25,29):
        for ins in (False,True):
            run(nn,1000,12,nn*1417,ins,0)
