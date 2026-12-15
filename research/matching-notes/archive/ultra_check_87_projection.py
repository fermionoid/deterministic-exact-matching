"""Round 87. Build the graph, count completions with added links zero,
and verify a full diagonal minor of the selector derivatives. Standard library."""
from collections import Counter
from itertools import product
from random import Random


class Graph:
    def __init__(self):
        self.sides=[]
        self.edges=[]
        self.labels={}
    def point(self,side):
        self.sides.append(side)
        return len(self.sides)-1
    def edge(self,l,r,red,label=None):
        assert self.sides[l]==0 and self.sides[r]==1
        self.edges.append((l,r,int(red)))
        index=len(self.edges)-1
        if label is not None:
            assert label not in self.labels
            self.labels[label]=index
        return index
    def swap_links(self,u,v):
        a,b,c=self.edges[u]
        d,e,f=self.edges[v]
        assert c==f==0
        return self.edge(a,e,0),self.edge(d,b,0)
    def pm(self,vertices,zero):
        """Enumerate by minimum residual degree, no path-completion formulas."""
        adj={i:{} for i in vertices}
        for i,(l,r,c) in enumerate(self.edges):
            if i in zero or l not in vertices:continue
            assert r in vertices and r not in adj[l]
            adj[l][r]=adj[r][l]=i
        def search(V,E):
            while V:
                u=min(V,key=lambda x:len(V & adj[x].keys()))
                choice=V & adj[u].keys()
                if len(choice)!=1:
                    for v in sorted(choice):
                        yield from search(V-{u,v},E|{adj[u][v]})
                    return
                v=choice.pop()
                V.remove(u)
                V.remove(v)
                E.add(adj[u][v])
            yield frozenset(E)
        return list(search(vertices.copy(),set()))
    def true(self,edges,T):
        assert sum(self.edges[i][2] for i in edges)==T
        cover=[v for i in edges for v in self.edges[i][:2]]
        assert len(cover)==len(self.sides)==len(set(cover))


def instance(weights):
    G=Graph()
    parts=[]
    slots=[]
    T=sum(weights)
    for i,w in enumerate(weights):
        k=max(2,w)
        L=[G.point(0) for _ in range(k)]
        R=[G.point(1) for _ in range(k)]
        off=[G.edge(a,b,0) for a,b in zip(L,R)]
        for j in range(k):G.edge(L[j],R[(j+1)%k],j<w,("x",i) if j==0 else None)
        parts.append(set(L+R))
        slots.append((off[0],off[1]))
    A=[G.point(0) for _ in range(T+1)]
    B=[G.point(1) for _ in range(T)]
    C=[G.point(1) for _ in range(T+1)]
    D=[G.point(0) for _ in range(T)]
    parts.append(set(A+B+C+D))
    anchors=[]
    for j in range(T):
        G.edge(A[j],B[j],1)
        G.edge(A[j+1],B[j],0)
        anchors.append(G.edge(D[j],C[j],0))
        G.edge(D[j],C[j+1],0)
    for j in range(T+1):G.edge(A[j],C[j],0,("y",j))
    slots.append((anchors[0],anchors[-1]))
    links={}
    for (_,p),(q,_) in zip(slots,slots[1:]):
        links[p,q]=G.swap_links(p,q)
    return G,parts,links


def graph_test(weights):
    G,parts,links=instance(weights)
    V=len(G.sides)
    T=sum(weights)
    assert len({(a,b) for a,b,_ in G.edges})==len(G.edges)
    assert sum(G.sides)*2==V
    degree=Counter(x for a,b,_ in G.edges for x in (a,b))
    red=Counter(x for a,b,c in G.edges if c for x in (a,b))
    assert max(degree.values())==3 and max(red.values())==1
    seen={0}
    while True:
        before=len(seen)
        for u,v,_ in G.edges:
            if u in seen or v in seen:seen.update((u,v))
        if len(seen)==before:break
    assert len(seen)==V
    zero={x for edgepair in links.values() for x in edgepair}
    lists=[G.pm(P,zero) for P in parts]
    assert list(map(len,lists))==[2]*len(weights)+[T+1]
    def count(M):return sum(G.edges[i][2] for i in M)
    support={j:set() for j in range(T+1)}
    coverage=set()
    total=0
    base=None
    for tuple_M in product(*lists):
        if sum(map(count,tuple_M))!=T:continue
        M=set().union(*tuple_M)
        G.true(M,T)
        total+=1
        coverage.update(M)
        X=tuple(i for i in range(len(weights)) if G.labels["x",i] in M)
        Y=[j for j in range(T+1) if G.labels["y",j] in M]
        assert len(Y)==1 and Y[0]+sum(weights[i] for i in X)==T
        j=Y[0]
        assert X not in support[j]
        support[j].add(X)
        if not X:base=M
    assert total==2**len(weights)
    assert len(coverage)==len(G.edges)-len(zero)
    for (p,q),pair in links.items():
        assert p in base and q in base
        switched=(base-{p,q})|set(pair)
        G.true(switched,T)
        coverage.update(switched)
    assert coverage==set(range(len(G.edges)))
    # Pick one monomial from each row; the indicated minor has precisely
    # one nonzero in each row and column, all diagonal, for arbitrary
    # original nonzero coefficients.
    cols=[min(row) for row in support.values()]
    assert all((x in support[i])==(i==j) for i,row in support.items()
               for j,x in enumerate(cols))
    m=len(weights)
    print("V E target, covered, surviving PM",V,len(G.edges),T,len(coverage),total)
    print("row size histogram",dict(sorted(Counter(map(len,support.values())).items())))
    print("minor size, elementary upper, conjugation upper",
          len(cols),2*(1+m*m),2*(m*m-m+2))
    assert len(cols)>2*(m*m-m+2)
    if T==100:assert len(cols)>2*(1+m*m)


# An optional finite sanity check on the differential bound. Here the
# coefficient in every y direction is also a matrix unit of rank one.
def detgrad(A,p):
    n=len(A)
    T=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    d=1
    for j in range(n):
        k=next(i for i in range(j,n) if T[i][j]%p)
        if k!=j:
            T[j],T[k]=T[k],T[j]
            d=-d
        pivot=T[j][j]
        d=d*pivot%p
        inv=pow(pivot,-1,p)
        T[j]=[a*inv%p for a in T[j]]
        for i in range(n):
            if i==j:continue
            q=T[i][j]
            T[i]=[(a-q*b)%p for a,b in zip(T[i],T[j])]
    return [d*T[j][n+i]%p for i in range(n) for j in range(n)]


def rank(rows,p):
    vs={}
    for v in rows:
        for j,a in enumerate(v):
            if not a:continue
            if j in vs:
                for k in range(j,len(v)):v[k]=(v[k]-a*vs[j][k])%p
            else:
                r=pow(a,-1,p)
                vs[j]=[b*r%p for b in v]
                break
    return len(vs)


def testgrad():
    m=7
    n=m+1
    p=1000000007
    rng=Random(87)
    blocks=[]
    for _ in range(2):
        A=[[rng.randrange(p) for j in range(n)] for i in range(n)]
        J=[]
        for x in product((0,1),repeat=m):
            T=[r[:] for r in A]
            for i,t in enumerate(x):T[i][i]+=t
            J.append(detgrad(T,p))
        blocks.append(J)
    ranks=[rank([row[:] for row in block],p) for block in blocks]
    joint=rank([u+v for u,v in zip(*blocks)],p)
    print("finite-field gradient ranks",ranks,joint)
    assert max(ranks)<=m*m-m+2 and joint<=2*(m*m-m+2)


if __name__=="__main__":
    graph_test([1,2,4,8,16,32,37])
    graph_test([1,2,4,8,16,32,25])
    testgrad()

