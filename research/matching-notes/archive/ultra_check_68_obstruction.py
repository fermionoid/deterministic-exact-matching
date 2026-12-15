"""Independent integer tests for two different obstructions in round 68.
Each M pair is represented by integers i,-i. u -> v means an edge {u,-v}.
"""
from collections import Counter, defaultdict
from functools import lru_cache

def rev(P):
    return tuple(-i for i in reversed(P))


class Pairs:
    def __init__(self):
        self.w={}
        self.arcs=defaultdict(dict)
        self.match={}
    def new(self,p=0):
        u=len(self.match)+1
        self.match[u]=p
        self.w[frozenset((u,-u))]=p
        return u
    def add(self,u,v,c):
        uv=frozenset([u,v])
        assert len(uv)==2 and uv not in self.w
        self.w[uv]=c
        self.arcs[u][-v]=c
        self.arcs[v][-u]=c
    def path(self,P,c=0):
        for x,y in zip(P,P[1:]):
            self.add(x,-y,c)
    def p(self,P):
        return sum(self.match[abs(i)] for i in P[:-1])
    def a(self,P):
        return sum(self.arcs[i][j] for i,j in zip(P,P[1:]))-self.p(P)
    def regular(self,P,closed=False):
        L=P[:-1] if closed else P
        return len({abs(v) for v in L})==len(L)
    def reach(self,source,limit):
        dist={source:0}
        done=set()
        while set(dist)-done:
            u=min(set(dist)-done,key=dist.get)
            done.add(u)
            for v,c in self.arcs[u].items():
                z=dist[u]+c+self.match[abs(u)]
                if z<=limit and z<dist.get(v,limit+1):
                    dist[v]=z
        return set(dist)
    def spectrum(self,fixed=()):
        # Work on the original unoriented graph; count matchings directly.
        vs=set(self.match)-set(fixed)
        V=frozenset(vs|{-v for v in vs})
        adj=defaultdict(dict)
        for uv,c in self.w.items():
            x,y=uv
            adj[x][y]=adj[y][x]=c
        @lru_cache(None)
        def rec(R):
            if not R:
                return Counter({0:1})
            i=min(R,key=lambda x:(len(R.intersection(adj[x])),x))
            ans=Counter()
            for j in R.intersection(adj[i]):
                for w,cnt in rec(R-{i,j}).items():
                    ans[w+adj[i][j]]+=cnt
            return ans
        base=sum(self.match[i] for i in vs)
        return {w-base:cnt for w,cnt in rec(V).items()}


def triangles(n):
    G=Pairs()
    g=G.new()
    for _ in range(n):
        x,y,z=[G.new() for j in range(3)]
        for sign in (-1,1):
            G.add(x,sign*y,-1)
            G.add(-x,sign*z,-1)
            G.add(g,sign*y,0)
            G.add(-g,sign*z,0)
        W=(x,y,-x,z,x)
        assert G.a(W)==-4 and not G.regular(W,closed=True)
    assert G.spectrum()=={0:1,-2:4*n}
    assert G.spectrum([g])=={0:1}
    print("triangles",n,"genuine",G.spectrum(),"irregular disjoint",n)


def grid(k):
    # One unit equals epsilon. r = k and q = 8*k in integer units.
    U=800000*k
    r=k
    q=8*k
    G=Pairs()
    h=G.new(3*U//2)
    t=G.new()
    o=G.new(q)
    s=G.new()
    z=G.new(r)
    b=[G.new(int(j>0)) for j in range(k)]
    v=[G.new(1) for _ in range(k)]
    x={(j,i):G.new() for j in range(k) for i in range(j+1,k)}
    G.path((h,t,o,s))
    G.path((s,b[0]),U//100)
    G.path(b)
    rows=[(b[j],)+tuple(x[j,i] for i in range(j+1,k)) for j in range(k)]
    cols=[(z,)+tuple(-x[j,i] for j in range(i))+(h,) for i in range(k)]
    for P in rows+cols:
        G.path(P)
    for u in v:
        G.path((u,z))
        for P in rows:
            G.path((P[-1],u))
    assert G.reach(o,128*q)=={o,s}
    assert sum(G.match.values())<2*U
    for i in range(k):
        for u in v:
            P=(s,)+tuple(b[:i])+rows[i]+(u,)
            Q=(u,)+cols[i]+(t,)
            C=P[:-1]+Q+(o,s)
            assert G.regular(C,True) and G.a(C)<=-U
            assert G.p(P)==i and G.a(Q)==-3*U//2-r-1
            assert G.p(C)==3*U//2+q+r+1+i
    # Compute all prefix candidates, including prefixes going into
    # other rows or using a different central choice.
    prefixes=defaultdict(list)
    def visit(P,paid):
        prefixes[P[-1]].append((paid,P))
        u=P[-1]
        paid+=G.match[abs(u)]
        if paid>=r:
            return
        for y in G.arcs[u]:
            if abs(y) not in map(abs,P):
                visit(P+(y,),paid)
    for start in (s,o):
        visit((start,),0)
    def d(Q,regular=True):
        best=r
        for j,y in enumerate(Q):
            for paid,P in prefixes[y]:
                if paid>=best:
                    continue
                W=P[:-1]+Q[j:]
                if regular and not G.regular(W):
                    continue
                if G.a(W)<-U//2:
                    best=paid
        return best
    for u in v:
        data=[]
        for i in range(k):
            Q=(u,)+cols[i]+(t,)
            data.append((d(Q),d(Q[1:])))
            assert d(Q,False)==0
        assert data==[(i,i+1) for i in range(k)],data
    if k<=5:
        tab=G.spectrum()
        assert all(w==0 or -2*U<=w<=-U for w in tab)
        assert tab[0]==1
        assert G.spectrum([h])=={0:1}
        print("grid",k,"pairs",len(G.match),"PM",sum(tab.values()),
              "spectrum",dict(sorted(tab.items())),"rises",data)
    else:
        print("grid",k,"pairs",len(G.match),"rises",data)
    # Covering a walk by its common hub does not force these local cuts.
    return G


if __name__=="__main__":
    for n in [1,2,4,8,16]:
        triangles(n)
    for k in range(2,9):
        grid(k)
