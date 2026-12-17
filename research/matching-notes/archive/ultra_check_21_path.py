"""Exact test on negative matching with all other edges M + integer."""
from ultra_check_21_graph import find,poss,Random,Counter

def test(n,S,W=None,show=False):
    E=[(2*i+1,(2*i+2)%(2*n)) for i in range(n)]+list(S)
    if W is None: W=[1]*len(E)
    M=3*sum(abs(x) for x in W)+5
    N=2*n
    adj=[[] for _ in range(N)]
    for (u,v),w in zip(E,W):
        adj[u].append((v,M+w))
        adj[v].append((u,M+w))
    for i in range(N): adj[i].append((i^1,-M))
    inf=M*(N+4)
    # min simple path by enumerating paths. M largest, can prune where accumulated path minus M > current max.
    good=[]
    for i in range(N):
        D=[inf]*N
        D[i]=0
        t=0
        for l in range(1,N):
            j=(i+l)%N
            t+=-M if j%2 else M+W[(j//2-1)%n]
            D[j]=t
        D0=D[:]
        mx=max(D0)
        stk=[(i,1<<i,0)]
        while stk:
            x,mask,w=stk.pop()
            for y,v in adj[x]:
                if mask>>y&1:continue
                a=w+v
                if a<D[y]:D[y]=a
                if a-(M if v>0 else 0)<mx:
                    stk.append((y,mask|1<<y,a))
        good.append([l for l in range(1,N) if l==1 or D[(i+l)%N]==D0[(i+l)%N]])
    def div(i):
        seg=[None]*(N+1)
        seg[0]=[]
        for d in range(N):
            for l in good[(i+d)%N]:
                if d+l>N: break
                if seg[d+l] is None or len(seg[d+l])>1+len(seg[d]):seg[d+l]=seg[d]+[l]
        return len(seg[N]),i,seg[N]
    a=min(div(i) for i in range(N))
    if show:print(a,good)
    return a[0],good

if __name__=='__main__':
    rng=Random(213)
    for n in range(4,13):
        E=poss(n)
        h=Counter()
        for it in range(30000):
            S=rng.sample(E,rng.randint(4,min(2*n,len(E))))
            a=find(n,S)
            if a:
                k,g=test(n,S)
                if k>max(h,default=1):
                    print('HIT',n,it,S,a[0],flush=True)
                    test(n,S,show=True)
                h[k]+=1
        print(n,h,flush=True)
