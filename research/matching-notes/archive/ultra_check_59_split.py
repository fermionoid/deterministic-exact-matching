"""Exercise both directions of the layer argument on directed examples with zero cycles."""
from heapq import heappop,heappush
from fractions import Fraction
from random import Random
from math import log,log2
from collections import Counter
L=96  # weights in units 1/L
def run(width,steps,seed):
    r=Random(seed); n=L*width
    adj=[{} for _ in range(n)];rev=[{} for _ in range(n)]
    p=[((i//width)%3) for i in range(n)]
    potentials=[r.randrange(-100,101) for _ in range(n)]
    for v in range(n):
        i=v//width
        for step in steps:
            for b in range(width):
                w=((i+step)%L)*width+b
                if v==w:continue
                # Every arc fee differs from its wrap count by a potential.
                adj[v][w]=(i+step)//L+potentials[w]-potentials[v]
                rev[w][v]=-adj[v][w]
    def dists(A,V,x):
        d={x:0};heap=[(0,x)]
        while heap:
            du,u=heappop(heap)
            if du!=d[u]:continue
            for v in A[u]:
                if v in V and d.get(v,10**10)>du+p[u]:
                    d[v]=du+p[u];heappush(heap,(d[v],v))
        return d
    def components(V):
        V=set(V)
        while V:
            x=min(V)
            S=set(dists(adj,V,x))&set(dists(rev,V,x))
            yield S;V-=S
    def potential(V):
        root=min(V); f={root:0}; q=[root]
        while q:
            u=q.pop()
            for v in adj[u].keys()&V:
                w=f[u]+adj[u][v]
                if v in f:assert w==f[v]
                else:f[v]=w;q.append(v)
        assert len(f)==len(V)
    deleted=set();stats=Counter()
    def divide(V):
        for x in sorted(V):
            d=dists(adj,V,x)
            y=max(d,key=d.get)
            if d[y]>=L//3:break
        else:
            potential(V);stats['balanced']+=1
            return
        R=dists(rev,V,y)
        balls=[{i for i in V if D[i]<L//8} for D in [d,R]]
        def wt(V):return sum(p[v] for v in V)
        assert not balls[0]&balls[1]
        t=int(wt(balls[1])<wt(balls[0]) or (wt(balls[1])==wt(balls[0]) and r.randrange(2)))
        D=(d,R)[t]; stats['backward' if t else 'forward']+=1
        assert wt(balls[t])*2<=wt(V)
        def layer(a):
            z={i for i in V if 2*D[i]<a<2*(D[i]+p[i])}
            m=sum(max(0,min(2*p[i],a-2*D[i])) for i in V)
            return Fraction(len(z)*2*L,m),a,z,m
        ratio,a,z,m=min(layer(a) for a in range(L//6+1,L//4,2))
        assert ratio<=24*log(12*width)
        A={i for i in V if 2*(D[i]+p[i])<a};B=V-A-z
        assert A and B and wt(A)*2<=wt(V)
        assert not any((adj,rev)[t][v].keys()&B for v in A)
        deleted.update(z)
        for S in components(V-z):
            assert S<=A or S<=B
            divide(S)
    V=set(range(n)); divide(V)
    for S in components(V-deleted):potential(S)
    assert len(deleted)<=24*width*(1+log(12*width)*(1+log2(12*width)))
    print(width,steps,'removed',len(deleted),dict(stats))
if __name__=='__main__':
    for w in (1,2,4,7):
        for steps in [(0,1),(-1,0,1)]:run(w,steps,w+10)

