"""Minimum binary-label change when both alternations of a given cycle are minimum.
The cycle vertices are 0,...,n-1 in order. The input lists the corresponding edge IDs.
Pass verify=True to check global optimality with a minimum-weight matching oracle.
"""
from itertools import combinations

def minimum(n, E):
    import networkx as nx
    G=nx.Graph()
    G.add_nodes_from(range(n))
    for j,(a,b,w,t) in enumerate(E):
        if not G.has_edge(a,b) or -w>G[a][b]['weight']:
            G.add_edge(a,b,weight=-w,id=j)
    H=nx.algorithms.matching.max_weight_matching(G,maxcardinality=True)
    if 2*len(H)!=n:return None
    return sum(E[G[a][b]['id']][2] for a,b in H)

def witness(t):
    stack=[t]
    s=[]
    while stack:
        v=stack.pop()
        if isinstance(v,int):s.append(v)
        else:stack.extend(v)
    return sorted(s)

def keep(dest,p,w,t):
    if p not in dest or dest[p][0]>w:
        dest[p]=w,t

def join(dest,U,V):
    for p,(a,r) in U.items():
        for q,(b,s) in V.items():
            keep(dest,p^q,a+b,(r,s))
    return dest

def solve(n,E,cycle,verify=True):
    if n<2 or n%2 or len(cycle)!=n or len(set(cycle))!=n:
        raise ValueError('supply an even cycle of distinct edge IDs')
    if any(j<0 or j>=len(E) or {E[j][0],E[j][1]}!={i,(i+1)%n} for i,j in enumerate(cycle)):
        raise ValueError('cycle index mismatch')
    edges=[[{} for i in range(n)] for j in range(n)]
    for j,(a,b,w,t) in enumerate(E):
        if not (0<=a<n and 0<=b<n and a!=b and isinstance(w,int) and t in (0,1)):
            raise ValueError('invalid input')
        keep(edges[a][b],t,w,j);keep(edges[b][a],t,w,j)
    res={}
    for k in [0,1]:
        X=cycle[k::2]
        p=sum(E[e][3] for e in X)%2
        c=sum(E[e][2] for e in X)
        if k==0:base=c
        if c!=base:raise ValueError('different costs on cycle')
        keep(res,p,c,X)
    if verify and base!=minimum(n,E):
        raise ValueError('cycle matchings not globally minimum')
    if len(res)==2:return {p:(v,witness(t)) for p,(v,t) in res.items()}
    return _interval_table(n,edges,res)

def derive(n,E):
    """Closed derivations only. No assumption that a boundary phase is optimal."""
    if n<2 or n%2:raise ValueError('even order required')
    edges=[[{} for i in range(n)] for j in range(n)]
    for j,(a,b,w,t) in enumerate(E):
        if not (0<=a<n and 0<=b<n and a!=b and isinstance(w,int) and t in (0,1)):
            raise ValueError('invalid input')
        keep(edges[a][b],t,w,j);keep(edges[b][a],t,w,j)
    return _interval_table(n,edges,{})

def _interval_table(n,edges,res):
    from functools import lru_cache
    D={}
    @lru_cache(maxsize=None)
    def link(a,d0,c,d2):
        # Connect the two exposed vertices of two disjoint existing blocks.
        V={}
        for i,I in D[a,d0].items():
            for j,J in D[c,d2].items():
                if edges[i][j]:
                    join(V,join({},I,J),edges[i][j])
        return V
    for a in range(n):
        D[a,1]={a:{0:(0,())}}
    for d in range(3,n,2):
        for a in range(n):
            layer={}
            for s in [0,2]:
                b=(a+s)%n
                k=(a if s else (a+d-2)%n)
                for i,U in D[b,d-2].items():
                    if edges[k][(k+1)%n]:
                        join(layer.setdefault(i,{}),U,edges[k][(k+1)%n])
            for d0 in range(1,d-1,2):
                b=(a+d0)%n
                for d2 in range(1,d-d0,2):
                    d1=d-d0-d2;c=(b+d1)%n
                    V=link(a,d0,c,d2)
                    if V:
                        for j,U in D[b,d1].items():
                            join(layer.setdefault(j,{}),U,V)
            D[a,d]=layer
    for a in range(n):
        for d in range(1,n,2):
            for p,(w,t) in link(a,d,(a+d)%n,n-d).items():
                keep(res,p,w,t)
    return {p:(w,witness(t)) for p,(w,t) in res.items()}
