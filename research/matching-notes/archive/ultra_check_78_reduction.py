"""Independent expansion and exact enumeration of raw perfect matchings, by marked edge identity."""
from collections import Counter,deque
from functools import lru_cache
from itertools import product,combinations,permutations
from random import Random

def direct(n,edges):
    ans=Counter()
    for ids in combinations(range(len(edges)),n//2):
        if sorted(v for i in ids for v in edges[i][:2])==list(range(n)):
            ans[sum(edges[i][2] for i in ids),sum(1<<i for i in ids)]+=1
    return ans

def colors(n,edges):
    nb=[[] for _ in range(n)]
    for i,j,*_ in edges:
        nb[i].append(j); nb[j].append(i)
    t=[None]*n
    for i in range(n):
        if t[i] is None:
            t[i]=0
            todo=[i]
            while todo:
                j=todo.pop()
                for k in nb[j]:
                    if t[k] is None:
                        t[k]=1-t[j];todo.append(k)
                    elif t[k]==t[j]:
                        return None
    return t

def expand(n,edges,rng):
    incident=[[] for _ in range(n)]
    for j,(u,v,r) in enumerate(edges):
        incident[u].append(j)
        incident[v].append(j)
    N=0
    G=[]
    ports={}
    for u,ids in enumerate(incident):
        assert ids
        rng.shuffle(ids)
        for i,j in enumerate(ids):
            ports[u,j]=N+2*i
        for a in range(2*len(ids)-2):
            G.append((N+a,N+a+1,0,0))
        N+=2*len(ids)-1
    G.extend((ports[u,j],ports[v,j],r,1<<j) for j,(u,v,r) in enumerate(edges))
    assert len(set(tuple(sorted(e[:2])) for e in G))==len(G)
    assert all(sum(i in e[:2] for e in G)<=3 for i in range(N))
    return N,G

class Out:
    def __init__(self):
        self.n=0
        self.edges=[]
        self.base=0
        self.cycles=[]
        self.aux=[]
        self.mid=[]
        self.extra=[]
    def vertices(self,n):
        v=self.n
        self.n+=n
        return tuple(range(v,self.n))
    def edge(self,u,v,r=0,mark=0,B=False):
        z=1<<len(self.edges)
        self.edges.append((u,v,r,mark))
        if B:self.base|=z
        return z
    def tag(self,mark=0):
        i,j,l,r=self.vertices(4)
        blue=self.edge(i,l,B=True)|self.edge(j,r,B=True)
        red=self.edge(i,j,1,mark)
        return l,r,blue,red
    def unit(self):
        a=self.tag()
        b=self.tag()
        p,q=self.vertices(2)
        pq=self.edge(p,q,B=True)
        for l,r,blue,red in (a,b):
            self.cycles.append((red,blue|pq|red|self.edge(l,p)|self.edge(r,q)))
        return a[0],b[1]
    def segment(self,h):
        first,last=self.unit()
        for _ in range(h-1):
            l,r=self.unit()
            self.edge(last,l)
            last=r
        return first,last

def construct(n,G,rng,trees=True,reverse=False,height=None,forcedF=None):
    col=colors(n,G)
    if forcedF is not None:F=forcedF
    elif col is None:
        perm=list(range(n));rng.shuffle(perm)
        F=list(zip(perm[::2],perm[1::2]))
    else:
        l=[i for i,v in enumerate(col) if not v]
        r=[i for i,v in enumerate(col) if v]
        rng.shuffle(r)
        assert len(l)==len(r)
        F=list(zip(l,r))
    incident=[[] for _ in range(n)]
    owner={}
    d=0
    for j,(u,v,red,mark) in enumerate(G):
        incident[u].append(j);incident[v].append(j)
        if red:
            d+=1
            if rng.randrange(2):u,v=v,u
            assert u not in owner
            owner[u]=(v,j,mark)
    h=d+1 if height is None else height
    A=Out()
    A.C=4*n*h
    A.d=d
    ends={}
    extra={}
    for v in range(n):
        aux,tail=A.segment(h)
        A.aux.append(aux)
        x,y=A.vertices(2)
        head,main=A.segment(h)
        mid=A.edge(x,y,B=True)
        A.edge(tail,x);A.edge(y,head)
        A.mid.append((x,y))
        js=incident[v][:]
        rng.shuffle(js)
        assert len(js)<=3
        if trees and len(js)>=2:
            near,far=A.vertices(2)
            A.edge(main,near)
            A.edge(near,far,B=True)
            ends[v,js[0]]=far
            if len(js)==3:
                a,b=A.vertices(2)
                A.edge(far,a)
                A.edge(a,b,B=True)
                far=b
            for i in js[1:]:ends[v,i]=far
        else:
            for i in js:ends[v,i]=main
        if v in owner:
            u,j,mark=owner[v]
            l,r,blue,red=A.tag(mark)
            L=A.edge(l,x)
            R=A.edge(r,y)
            A.cycles.append((red,blue|mid|red|L|R))
            if reverse:l,r=r,l
            extra[j]=(v,u,r,l,red,L,R)
    for u,v in F:A.edge(A.aux[u],A.aux[v])
    for j,(u,v,red,mark) in enumerate(G):
        if not red:
            A.edge(ends[u,j],ends[v,j],mark=mark)
        else:
            a,b,p,q,e,L,R=extra[j]
            f=A.edge(p,ends[a,j])
            g=A.edge(q,ends[b,j])
            A.extra.append((e,L,R,f,g))
    return A

def enumerate_pm(A,allow=None,forced=0,need_distro=True):
    n=A.n
    if allow is None:allow=(1<<len(A.edges))-1
    adj=[[] for _ in range(n)]
    full=(1<<n)-1
    added=mark=0
    for idx,(u,v,r,m) in enumerate(A.edges):
        z=1<<idx
        if z&forced:
            assert z&allow
            if not ((full>>u)&(full>>v)&1):
                return Counter(),0
            full^=(1<<u)|(1<<v)
            added+=r;mark|=m
        if z&allow:
            adj[u].append((1<<v,r,m,z))
            adj[v].append((1<<u,r,m,z))
    @lru_cache(None)
    def go(mask):
        if not mask:return {(0,0):1},0
        b=mask&-mask
        i=b.bit_length()-1
        totals={}
        union=0
        for q,r,m,z in adj[i]:
            if not q&mask: continue
            child,used=go(mask^b^q)
            if child:
                union|=used|z
                for (h,ids),cnt in child.items():
                    key=(h+r,ids|m) if need_distro else (0,0)
                    totals[key]=totals.get(key,0)+cnt
        return totals,union
    values,used=go(full)
    return Counter({(h+added,i|mark):v for (h,i),v in values.items()}),used|forced

def check_base(A):
    assert len({(min(u,v),max(u,v)) for u,v,*_ in A.edges})==len(A.edges)
    assert all(u!=v for u,v,*_ in A.edges)
    degree=Counter(x for u,v,*_ in A.edges for x in [u,v])
    red=[(u,v) for u,v,r,m in A.edges if r]
    assert len(red)==A.C+A.d
    assert len({x for uv in red for x in uv})==2*len(red)
    assert all(degree[x]==2 for uv in red for x in uv)
    def valid(mask):
        d=[0]*A.n
        R=0
        for i,(u,v,r,m) in enumerate(A.edges):
            if mask>>i&1:
                d[u]+=1;d[v]+=1
                R|=r<<i
        assert set(d)=={1}
        return R
    assert valid(A.base)==0
    for r,delta in A.cycles:
        assert delta.bit_count()==6 and valid(A.base^delta)==r
    return max(degree.values())

def depth(A,allow):
    E=[e for i,e in enumerate(A.edges) if allow>>i&1]
    col=colors(A.n,E)
    if col is None:return None
    pos={}
    for i,(u,v,r,m) in enumerate(A.edges):
        if A.base>>i&1:
            j=len(pos)//2
            pos[u]=pos[v]=j
    n=A.n//2
    adj=[[] for _ in range(n)]
    ind=[0]*n
    for i,(u,v,r,m) in enumerate(A.edges):
        if (allow>>i)&1 and not r and not (A.base>>i)&1:
            if col[u]:u,v=v,u
            adj[pos[u]].append(pos[v]);ind[pos[v]]+=1
    todo=[i for i,x in enumerate(ind) if x==0]
    dist=[0]*n
    c=0
    while todo:
        i=todo.pop()
        c+=1
        for j in adj[i]:
            dist[j]=max(dist[j],dist[i]+1)
            ind[j]-=1
            if not ind[j]:todo.append(j)
    assert c==n
    return max(dist)

def validate(n,edges,seed,trees,reverse=False):
    rng=Random(seed)
    truth=direct(n,edges)
    N,G=expand(n,edges,rng)
    A=construct(N,G,rng,trees,reverse)
    deg=check_base(A)
    assert deg<=(3 if trees else 5)
    d=depth(A,(1<<len(A.edges))-1)
    if colors(n,edges) is not None and not reverse:assert d is not None
    if d is not None:assert d<=(5 if trees else 2)
    values,used=enumerate_pm(A)
    high=Counter({(r-A.C,z):count for (r,z),count in values.items() if r>=A.C})
    assert high==truth,(n,edges,seed,trees,reverse,high,truth)
    counts=Counter()
    for (r,z),cnt in values.items():counts[r]+=cnt
    assert counts[0]==1 and counts[1]==A.C+A.d
    assert all(counts[j]>0 for j in range(A.C//2+A.d+1))
    assert used&A.base==A.base and all(used&z==z for r,z in A.cycles)
    if used.bit_count()!=len(A.edges):
        assert enumerate_pm(A,allow=used)==(values,used)
        if d is not None:assert depth(A,used)<=d
    return A,counts,used,d,deg

if __name__=='__main__':
    edges=[(0,1,1)]
    for tr in (True,False):
        A,f,used,d,deg=validate(2,edges,0,tr)
        print('single red',tr,'n',A.n,'C',A.C,'depth',d,'counts',[f[i] for i in range(A.C+A.d+1)])
    for seed in range(3):
        A,f,used,d,deg=validate(2,[(0,1,1),(0,1,1),(0,1,0)],seed,True)
        print('parallel',seed,A.n,A.C,d,deg,[f[A.C+i] for i in range(3)])
