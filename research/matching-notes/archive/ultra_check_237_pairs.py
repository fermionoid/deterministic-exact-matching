"""Search finite graphs for a mod 3 affine bit with no certificate of size at most two."""
from itertools import combinations
from collections import defaultdict,Counter
def pm(n,E,limit=5000):
    adj=[[] for i in range(n)]
    for j,(x,y) in enumerate(E):
        adj[x].append((y,j))
        adj[y].append((x,j))
    acc=[]
    def rec(v,sel):
        if not v:
            acc.append(tuple(sorted(sel)))
            return
        i=(v&-v).bit_length()-1
        v-=1<<i
        for j,e in adj[i]:
            if v>>j&1:
                rec(v^(1<<j),sel+[e])
                if len(acc)>limit: return
    rec((1<<n)-1,[])
    return acc
def search(n,E,limit=5000):
    P=pm(n,E,limit)
    l=len(E)
    if len(P)>limit or len(P)<2:return -1
    pins=defaultdict(list)
    sq=defaultdict(list)
    q=[]
    for j,M in enumerate(P):
        for a in combinations(M,2):
            pins[a].append(j)
            sq[tuple(e for e in M if e not in a)].append(j)
        q.append(sum(1<<e for e in M))
    if any(len(a)==1 for a in pins.values()):return 0
    full=(1<<l)-1
    def sub(U,V):
        a,b=U;c,d=V
        u=a|b;v=c|d
        return (a&~v)|(d&~u)|(b&c),(b&~v)|(c&~u)|(a&d)
    basis={}
    def pivot(row):
        while True:
            x,y=row
            if not (x|y):return
            p=((x|y)&-(x|y)).bit_length()-1
            if y>>p&1:row=y,x
            if p in basis:row=sub(row,basis[p])
            else:
                basis[p]=row
                return
    pivot((q[0],0))
    for g in sq.values():
        for t in g[1:]:
            pivot((q[t]&~q[g[0]],q[g[0]]&~q[t]))
    qs=[(x,0) for x in q]
    for p in sorted(basis):
        a=basis[p]
        qs=[sub(v,a) if v[0]>>p&1 else sub(v,a[::-1]) if v[1]>>p&1 else v for v in qs]
    space=sorted(set(qs))
    mp={v:i for i,v in enumerate(space)}
    req={tuple(sorted(set(mp[qs[i]] for i in g))) for g in pins.values()}
    if any(len(a)<2 for a in req):return 1
    req=sorted(req,key=len)
    def value(w):
        return [(u[1]|u[0]).bit_count() for u in w]
    def dfs(f):
        for x,y,c in f:
            if (x|y)==0 and c==2:return
        p=-1
        for g in req:
            W={f[i] for i in g}
            if len(W)==1:return
            if (0,0,1) in W and (0,0,0) in W:continue
            if p<0:
                p=next(i for i in g if f[i][0]|f[i][1])
        if p<0:
            p=next((i for i,(x,y,c) in enumerate(f) if x|y),-1)
            if p<0:return [v[2] for v in f]
        x,y,c=f[p]
        b=(x|y)&-(x|y)
        for ans in [0,1]:
            a,d,k=(x,y,(c-ans)%3) if b&x else (y,x,(ans-c)%3)
            new=[(*sub((u,v),(a,d)),(e-k)%3) if u&b else (*sub((u,v),(d,a)),(e+k)%3) if v&b else (u,v,e) for u,v,e in f]
            r=dfs(new)
            if r:return r
    sol=dfs([(x,y,0) for x,y in space])
    if sol:
        print("YES",n,E,len(P),[sol[mp[u]] for u in qs],flush=True)
        return 3
    return 2
if __name__=="__main__":
    import random
    random.seed(237)
    for m in range(5,13):
        total=Counter()
        for d in [3,4]:
            for a in combinations(range(1,m),d-1):
                E=[(i,m+((i+j)%m)) for i in range(m) for j in (0,)+a]
                v=search(2*m,E)
                total[v]+=1
                if v==3:quit()
        print(m,total,flush=True)

