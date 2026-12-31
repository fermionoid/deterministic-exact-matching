"""Check ear extractions on matching-covered multigraphs without solver packages."""
from collections import Counter
from itertools import combinations
from random import Random

rng=Random(231)
stats=Counter()


def pairs(vs,edge):
    if not vs:
        yield frozenset()
        return
    x=min(vs)
    for i,(u,v) in enumerate(edge):
        if x in (u,v) and u in vs and v in vs:
            for rest in pairs(vs-{u,v},edge):
                yield rest|{i}


def reachable(seed,edges,E):
    V={seed}
    while True:
        old=len(V)
        for e in edges:
            u,v=E[e]
            if u in V or v in V:
                V.add(u);V.add(v)
        if old==len(V):
            return V


def complete_masks(n):
    E=list(combinations(range(n),2))
    match=list(pairs(set(range(n)),E))
    unions={frozenset()}
    for M in match:
        unions.update([u|M for u in unions])
    for mask in sorted(unions, key=lambda s:tuple(sorted(s))):
        if len(reachable(0,mask,E))==n:
            yield [E[i] for i in sorted(mask)]


def getpath(edges,E,x,y):
    trace={x:[]}
    Q=[x]
    for w in Q:
        for e in edges:
            u,v=E[e]
            if w in (u,v):
                z=u^v^w
                if z not in trace:
                    Q.append(z)
                    trace[z]=trace[w]+[(w,e,z)]
        if y in trace:
            return trace[y]
    assert False


def sign(M,E):
    word=[v for i in sorted(M) for v in E[i]]
    return (-1)**sum(x>y for x,y in combinations(word,2))


def trail(edges,E,start):
    seq=[]
    edges=set(edges)
    x=start
    while True:
        e=next((j for j in edges if x in E[j]),None)
        if e is None:
            break
        edges.remove(e)
        y=E[e][0]^E[e][1]^x
        seq.append((x,e,y))
        x=y
    return seq


def check(V,E,PM,signs,W,M,X,pins=None):
    n=len(V)//2
    h={}
    val={}
    def plus(path,i):
        assert i<n
        b=Counter()
        for u,e,v in path:
            assert {u,v}==set(E[e])
            h.setdefault(u,i)
            h.setdefault(v,i)
            c=1 if E[e]==(u,v) else -1
            row=val.setdefault(e,{})
            assert i not in row
            row[i]=c
            b[E[e][0]]+=c
            b[E[e][1]]-=c
        assert all(b[v]==((v==pins[0])-(v==pins[1]) if pins and i==0 else 0) for v in V)
    if pins is None:
        path=trail(M^X,E,E[min(M^X)][0])
        if len(path)!=len(M^X):
            return
        assert path[0][0]==path[-1][-1]
        stats["cycles"]+=1
        if len(path)==2:
            stats["parallel base"]+=1
    else:
        path=trail(M^X,E,pins[0])
        assert path[-1][-1]==pins[1]
        stats["pinned"]+=1
    plus(path,0)
    i=0
    while len(h)<len(V):
        i+=1
        e=next(e for e,(x,y) in enumerate(E) if (x in h)!=(y in h))
        x,y=E[e]
        if x not in h:
            x,y=y,x
        ear=[(x,e,y)]
        new=set()
        while y not in h:
            assert y not in new
            new.add(y)
            g=M if len(ear)%2 else W[e]
            f=next(k for k in g if y in E[k])
            z=y^E[f][0]^E[f][1]
            ear.append((y,f,z))
            y=z
        assert x!=y and len(ear)>=3 and len(ear)%2==1
        ret=getpath(val,E,y,x)
        loop=ear+ret
        stats["ears"]+=1
        stats["odd closure"]+=len(loop)%2
        plus(loop,i)
    assert all(min(p)==max(h[E[e][0]],h[E[e][1]]) for e,p in val.items())
    a=sum(h.values())//2
    assert sum(h.values())==2*a and 0<=a<=n*(n-1)//2
    expect={M} if pins else {M,X}
    actual={}
    for F in PM:
        if not all(e in val for e in F):
            continue
        # Explicit signed polynomial product truncated at a, over integers.
        poly={0:signs[F]}
        for e in F:
            nxt={}
            for j,num in poly.items():
                for l,t in val[e].items():
                    if j+l<=a:
                        nxt[j+l]=nxt.get(j+l,0)+num*t
            poly=nxt
            if not poly:
                break
        assert not any(k<a and v for k,v in poly.items())
        if poly.get(a):
            actual[F]=poly[a]
    assert set(actual)==expect and all(abs(v)==1 for v in actual.values())
    assert pins or sum(actual.values())==0
    assert {F for F,v in actual.items() if v%2}==expect
    if any(len(row)>=3 for row in val.values()):
        stats["three exponents"]+=1


def graph(n,edge,sample=False):
    V=set(range(n))
    E=[(x,y) if rng.randrange(2) else (y,x) for x,y in edge]
    rng.shuffle(E)
    PM=list(pairs(V,E))
    W={e:M for M in PM for e in M}
    assert len(W)==len(E)
    signs={M:sign(M,E) for M in PM}
    stats["graphs "+str(n)]+=1
    J={}
    for u,v in combinations(range(n),2):
        X=next(pairs(V-{u,v},E),None)
        if X is not None:
            J[u,v]=X
    Mlist=PM if not sample else rng.sample(PM,min(4,len(PM)))
    for M in Mlist:
        for X in (PM if not sample else rng.sample(PM,min(8,len(PM)))):
            if M!=X:
                check(V,E,PM,signs,W,M,X)
        for uv,X in J.items():
            if not sample or rng.randrange(3)==0:
                check(V,E,PM,signs,W,M,X,uv)
                if not any(set(uv)==set(e) for e in E):
                    stats["pinned nonedge"]+=1


if __name__=='__main__':
    for n in (2,4,6):
        for G in complete_masks(n):
            graph(n,G)
    print("simple",dict(stats),flush=True)
    stats.clear()
    for n in (2,4,6,8,10):
        for j in range(80):
            # A fixed Hamilton cycle plus several additional random matchings.
            # Numbered parallel edges retained, directions chosen independently.
            G=[(i,(i+1)%n) for i in range(n)]
            for k in range(rng.randint(0,2)):
                A=list(range(n))
                rng.shuffle(A)
                G.extend(zip(A[::2],A[1::2]))
            G.append(rng.choice(G))
            graph(n,G,True)
    print("parallel",dict(stats))

