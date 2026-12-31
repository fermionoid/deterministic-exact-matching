"""Build and verify actual red/blue graph, directed certificates and marginal identities."""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import defaultdict,Counter

class Example:
    def __init__(self,N):
        assert N%2 and N>=3
        self.N=N
        self.n=0
        self.e=[]
        def verts(n):
            self.n+=n
            return list(range(self.n-n,self.n))
        def edge(u,v,w):
            self.e.append((u,v,w))
            return len(self.e)-1
        port=[]
        self.local=[]
        self.cycles=[]
        for i in range(N):
            a,b=verts(5),verts(5)
            C=[[edge(t[j],t[(j+d)%5],w) for j in range(5)]
               for t,d,w in [(a,1,1),(b,2,0)]]
            spokes=[edge(x,y,0) for x,y in zip(a,b)]
            self.local.append([spokes]+[
                [spokes[j]]+[C[h][(j+z*d)%5] for h,d in enumerate((1,2)) for z in (1,3)]
                for j in range(5)])
            self.cycles.append(C[0]+C[1])
            port.append(spokes[0])
        U=2*N+2
        a,b=verts(U),verts(U)
        diag=[edge(x,y,1) for x,y in zip(a,b)]
        self.Q=diag
        self.swaps=[]
        self.wind=[]
        for R in (list(range(N+2)),[0]+list(range(N+2,U))):
            dirs=[[],[]]
            for x,y in zip(R,R[1:]+R[:1]):
                f,g=edge(a[x],b[y],2),edge(a[y],b[x],0)
                dirs[0].append(f)
                dirs[1].append(g)
                self.swaps.append((x,y,f,g))
            for row in dirs:
                self.wind.append(row+[diag[j] for j in range(U) if j not in R])
        port.append(diag[0])
        p,q=verts(2)
        self.hub=edge(p,q,0)
        self.gates=[]
        for j in port:
            u,v,c=self.e[j]
            self.gates.append((j,edge(u,p,c),edge(q,v,0)))
        self.oldn=self.n
        self.roads=[]
        deg=[[] for i in range(self.n)]
        for j,(u,v,c) in enumerate(self.e):
            deg[u].append((j,0))
            deg[v].append((j,1))
            self.roads.append([u]+(verts(2) if c==2 else [])+[v])
        self.split={}
        for u,nbs in enumerate(deg):
            d=len(nbs)
            if d<=3: continue
            r=[u]+verts(2*d-4)
            self.split[u]=r
            for pos,(j,s) in zip([0]+list(range(0,len(r),2))+[len(r)-1],nbs):
                self.roads[j][-s]=r[pos]
        self.col={}
        for j,r in enumerate(self.roads):
            for h,(u,v) in enumerate(zip(r,r[1:])):
                uv=min(u,v),max(u,v)
                assert uv not in self.col
                self.col[uv]=int(self.e[j][2] and h%2==0)
        for r in self.split.values():
            for u,v in zip(r,r[1:]):
                uv=min(u,v),max(u,v)
                assert uv not in self.col
                self.col[uv]=0
        d=Counter(i for e in self.col for i in e)
        assert len(d)==self.n and max(d.values())==3 and min(d.values())==2
        graph=defaultdict(list)
        for u,v in self.col:
            graph[u].append(v)
            graph[v].append(u)
        todo=[0]
        seen={0}
        for u in todo:
            for v in graph[u]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        assert len(seen)==self.n

    def orient(self,j):
        """Directed arcs of a defect, with the split vertices joined on their paths."""
        ans=[]
        inside=defaultdict(list)
        for e in self.cycles[j]:
            u,v,_=self.e[e]
            a,b=self.roads[e]
            ans.append((a,b))
            if u in self.split: inside[u].append((a,1))
            if v in self.split: inside[v].append((b,0))
        for u,l in inside.items():
            r=self.split[u]
            i,j=[r.index(v) for v,d in sorted(l,key=lambda x:x[1])]
            if i!=j:
                d=1 if i<j else -1
                ans.extend((r[p],r[p+d]) for p in range(i,j,d))
        assert len(ans)<=14 and sum(self.col[min(u,v),max(u,v)] for u,v in ans)==5
        assert Counter(u for u,v in ans)==Counter(v for u,v in ans)
        return ans

    def qmatch(self,t):
        if t<0: return self.wind[-t-1]
        if t==0: return self.Q
        x,y,f,g=self.swaps[t-1]
        r=self.Q[:]
        r[x],r[y]=f,g
        return r

    def project(self,values):
        """Affine lift from undirected marginals. Keys are normalized vertex pairs."""
        ans={}
        sums=defaultdict(int)
        def emit(a,b,x):
            assert 0<=x<=1
            ans[min(a,b),max(a,b)]=x
            sums[a]+=x
            sums[b]+=x
        for j,r in enumerate(self.roads):
            x=values.get(j,0)
            for a,b in zip(r,r[1:]):
                emit(a,b,x)
                x=1-x
        for r in self.split.values():
            for a,b in zip(r,r[1:]):
                emit(a,b,1-sums[a])
        assert set(ans)==set(self.col) and len(sums)==self.n and set(sums.values())=={1}
        return ans

    def directed(self,types,q,z):
        """types 0..5 = doubled PM, 6/7 = oriented five-cycles."""
        pm=set(self.qmatch(q))
        rest={}
        for i,t in enumerate(types):
            if t<6:
                pm.update(self.local[i][t])
            else:
                for j in self.cycles[i]: rest[j]=F(1,2)
        if z>=0 and self.gates[z][0] in pm:
            e,a,b=self.gates[z]
            pm.remove(e)
            pm.update([a,b])
        else:
            pm.add(self.hub)
        rest.update(dict.fromkeys(pm,1))
        P=self.project(rest)
        C=[(x,y) for (u,v),t in P.items() if t==1 for x,y in ((u,v),(v,u))]
        for j,t in enumerate(types):
            if t>=6: C.extend((a,b) if t==6 else (b,a) for a,b in self.orient(j))
        assert len(C)==self.n and len({a for a,b in C})==self.n and len({b for a,b in C})==self.n
        assert len(C)==sum(int(2*x) for x in P.values())
        assert all(P[min(u,v),max(u,v)]==(1 if (v,u) in pairs else F(1,2)) for pairs in [set(C)] for u,v in C)
        return C,sum(self.col[min(a,b),max(a,b)] for a,b in C)

def hsum(arc,h):
    return sum((1 if u<v else -1)*h[min(u,v),max(u,v)] for u,v in arc)

def collide(g,group):
    # Dynamic programming only to build a certificate, not used in the existence proof.
    zero=(0,)*len(g[0])
    D={(zero,0):[]}
    for i in group:
        old=D.copy()
        for (v,t),l in old.items():
            for d in (1,-1):
                k=tuple(x+d*y for x,y in zip(v,g[i])),(t+1)%4
                if k==(zero,2): return l+[(i,d)]
                if k not in D: D[k]=l+[(i,d)]
    raise AssertionError('no collision')

def verify(N,s,H,rng):
    b=N//10
    assert (28*b*H+1)**s<2**(b-1-b//2)
    E=Example(N)
    # Check PM costs for the two windings and for the nonwinding mode.
    vals=set()
    for j in range(-4,1):
        _,t=E.directed([0]*N,j,N)
        vals.update(range(t//2,t//2+2*N+1,2))
    assert vals==set(range(N,5*N+5))-{3*N+2}
    for rep in range(6):
        h=[{e:rng.randint(-H,H) for e in E.col} for _ in range(s)]
        g=[tuple(hsum(E.orient(i),a) for a in h) for i in range(N)]
        k=[0,N//8,N//8,1,N//10,N//8][rep]
        pin=[0 if rep==1 else 1 if rep==2 else rng.randrange(6) for i in range(k)]
        a=sum(t>0 for t in pin)
        n=N-k
        w=N-2*a
        rho=F(w,2*n)
        J=[dict(collide(g,range(k+b*j,k+b*j+b))) for j in range(4)]
        D=set().union(*J)
        B=len(D)
        mean=[F(0)]*N
        for j in range(4):
            bj=len(J[j])
            assert bj%4==2
            p=(4*rho-F(5,4))/3
            m=(2*w-5*bj)//4
            q=(m-p*(B-bj))/(n-B)
            types=pin[:]
            cum=F(rng.randrange(13),13)
            for i in range(k,N):
                if i in J[j]:
                    mean[i]+=F(5,16)
                    types.append(6 if J[j][i]>0 else 7)
                else:
                    v=p if i in D else q
                    assert 0<=v<=1
                    mean[i]+=v/4
                    types.append(rng.randint(1,5) if int(cum+v)>int(cum) else 0)
                    cum+=v
            assert sum(0<t<6 for t in types[k:])==m
            C,t=E.directed(types,rng.randrange(len(E.swaps)+1),rng.randrange(-1,N+1))
            assert t==2*(3*N+2) and not any(hsum(C,x) for x in h)
        assert set(mean[k:])=={rho}
    print(N,s,H,E.n,len(E.col),'true spectrum',min(vals),max(vals),'except',3*N+2,'covers',24,flush=True)

if __name__=='__main__':
    rng=Random(316)
    for args in [(301,1,10),(501,2,1)]:
        verify(*args,rng)
