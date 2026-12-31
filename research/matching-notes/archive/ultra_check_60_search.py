"""Exploratory graph sampler. Ranks mod a large prime are for candidate selection only."""
from random import Random
from collections import Counter
import sys
def evaluate(n,extra,p):
    mod=1000003
    N=2*n
    adj=[[] for i in range(N)]
    for j,(u,v) in enumerate(extra):
        adj[u].append((v,j));adj[v].append((u,j))
    d=[[sum(p)+1]*N for _ in range(N)]
    C=[]
    for s in range(N):
        def walk(x,seen,used,c):
            d[s][x]=min(d[s][x],c)
            for v,j in adj[x]:
                if v==s:
                    if s%2==0 and (seen&((1<<(s//2))-1))==0:
                        C.append((c,used|(1<<j)))
                elif not seen>>(v//2)&1:walk(v^1,seen|(1<<(v//2)),used|(1<<j),c+p[v//2])
        walk(s^1,1<<(s//2),0,p[s//2])
    h=max(x for row in d for x in row if x<=sum(p))
    piv={};last=0
    for cost,mask in sorted(set(C)):
        r={j:1 for j in range(len(extra)) if mask>>j&1}
        while r:
            i=min(r)
            if i not in piv:
                z=pow(r[i],-1,mod)
                piv[i]={j:v*z%mod for j,v in r.items()}
                last=cost;break
            z=r[i]
            for j,v in piv[i].items():
                y=(r.get(j,0)-v*z)%mod
                if y:r[j]=y
                else:r.pop(j,None)
    return last,h,len(piv),len(C)
def search(n,count,seed):
    rng=Random(seed)
    E={(min(2*i+1,(2*i+2)%(2*n)),max(2*i+1,(2*i+2)%(2*n))) for i in range(n)}
    free=[(u,v) for u in range(2*n) for v in range(u+1,2*n) if u^1!=v and (u,v) not in E]
    best=0;stats=Counter()
    current=set();cs=0
    for it in range(count):
        if it%120==0:
            S=set(rng.sample(free,rng.randrange(n//2,n+n//2)))
            p=[1]*n if rng.random()<.4 else [rng.choice([1,1,1,0,0]) for _ in range(n)]
            if not sum(p):continue
            cs=0
        else:
            S=current.copy();p=weights[:]
            r=rng.random()
            if r<.20:
                u=rng.randrange(n);p[u]=1-p[u]
                if not sum(p):continue
            elif r<.6 and S:S.remove(rng.choice(sorted(S)))
            elif len(S)<2*n:S.add(rng.choice(free))
            else:continue
        g,h,dim,z=evaluate(n,sorted(E|S),p)
        rate=g/h
        stats[round(rate,1)]+=1
        if rate>best:
            print('best',n,it,rate,g,h,dim,z,sorted(S),p,flush=True)
            best=rate
        score=rate+0.02*(g/sum(p))
        if score>=cs or rng.random()<.03:
            current=S;weights=p;cs=score
    print('done',n,sorted(stats.items()),flush=True)
if __name__=='__main__':
    for j in map(int,sys.argv[2:]):search(j,int(sys.argv[1]),8718+j)

