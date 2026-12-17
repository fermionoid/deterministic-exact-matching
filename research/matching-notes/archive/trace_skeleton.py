"""Search for a failure of coloring only suffix-span entrance positions."""
from itertools import combinations, product
from random import Random
import sys
q = 1000000007
def extend(rows, v):
    v = v[:]
    for i, row in sorted(rows.items()):
        if (a:=v[i]):
            v = [(x - y*a)%q for x,y in zip(v,row)]
    i=next((j for j,x in enumerate(v) if x),None)
    if i is None:
        return False
    b=pow(v[i],-1,q)
    rows[i]=[(b*x)%q for x in v]
    return True
def trial(n, d, k, rng,full=False):
    """d fixed sources, use arbitrary downstream targets. vectors stored as lists."""
    V=[[0]*(d*(k+1)) for v in range(n)]
    for i in range(d): V[i][i]=1
    paths=[[] for _ in range(n)]
    for i in range(d):
        paths[i].append(((i,),(),0))
    E=[]
    for v in range(d,n):
        for u in rng.sample(range(v),rng.randrange(1,min(3,v)+1)):
            c=(rng.randrange(4)<1)
            E.append((u,v,int(c)))
            w=rng.randrange(1,q)
            for a in range(d*c,len(V[v])):
                V[v][a]=(V[v][a]+w*V[u][a-d*c])%q
            for a,b,t in paths[u]:
                if t+c<=k:
                    paths[v].append((a+(v,),b+(int(c),),t+c))
    marks={}
    for v in range(n):
        for a,b,t in paths[v]:
            mask=1<<a[-1]|1<<a[0]
            rows={}
            for i in reversed(range(len(a))):
                f=V[a[i]]
                s=sum(b[i:])*d
                if extend(rows,[0]*s+f[:len(f)-s]) and i+1<len(a):
                    mask|=1<<a[i+1]
                if full:
                    for j in range(1,k+1):
                        if (i+1<len(a) and b[i]):
                            mask|=1<<a[i+1]
            marks[a,b]=mask
    for T in combinations(range(d,n),d):
        if any(not paths[v] for v in T): continue
        ls=list(map(len,[paths[v] for v in T]))
        size=1
        for z in ls:size*=z
        if size>3000:continue
        good=set()
        bad={}
        for ps in product(*(paths[v] for v in T)):
            c=sum(t for a,b,t in ps)
            if c>k or c in good:continue
            masks=[marks[a,b] for a,b,t in ps]
            if len(set(a[0] for a,b,t in ps))<d:continue
            if sum(map(lambda p:len(p[0]),ps))==len(set(v for a,b,t in ps for v in a)):
                good.add(c)
                continue
            if c not in bad and all(not x&y for x,y in combinations(masks,2)):
                bad[c]=(ps,[[v for v in range(n) if x>>v&1] for x in masks])
        if set(bad)-good:
            c=min(set(bad)-good)
            return (E,T,c,bad[c])
if __name__=='__main__':
    d,k,lim=map(int,sys.argv[1:4])
    rng=Random(20261214)
    for i in range(lim):
        n=rng.randrange(2*d+1, min(16,2*d+9))
        if (r:=trial(n,d,k,rng,len(sys.argv)>4)):
            print(i,r)
            break
    else: print('no failure',d,k,lim)
