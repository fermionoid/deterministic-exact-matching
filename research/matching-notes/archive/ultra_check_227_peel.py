"""Replay vertex reductions and component thresholds on smaller instances.
Requires NetworkX. The proof in ultra_review_227.md gives the actual scales.
"""
from itertools import combinations
from collections import Counter
import networkx as nx

def run(lam,m,d,phase,reverse=False):
    assert lam%2==0 and m%2 and d>3*lam/2
    a,b=0,m
    S=frozenset(range(m)); T=frozenset(range(m,2*m))
    L=4*d-2; n=L+2*m; V=frozenset(range(n))
    def c(j):return 2*m+j%L
    def phi(i):
        j=min(i,L-i)
        return (j+1)//2 if j%2 else -j//2
    links=[c(0),c(3*lam-1)]
    N={frozenset((a,b))}
    for side in (S,T):
        start=min(side)
        N.update(frozenset((x,x+1)) for x in range(start+1,start+m,2))
    N.update(frozenset((c(i),c(i+1))) for i in range(L)
             if (i<2*d-1 and i%2==1) or (i>2*d-1 and i%2==0))
    cost={}
    def add(u,v):
        pair=frozenset((u,v))
        cost[pair]=lam*(int(len(pair&S)==1)-int(a in pair)+int(b in pair and max(pair)>=2*m))+phase*int(pair not in N)
    for u,v in combinations(range(2*m),2):add(u,v)
    for i in range(L):add(c(i),c(i+1))
    for x in links:add(b,x)
    big=2*n*(1+max(map(abs,cost.values())))+1
    graph=nx.Graph()
    graph.add_nodes_from(V)
    for pair,w in cost.items():
        u,v=pair
        graph.add_edge(u,v,weight=big-w)
    def opt(g):
        selected=nx.max_weight_matching(g)
        return sum(g[u][v]['weight'] for u,v in selected)
    value=opt(graph)
    assert value==n*big//2-phase*d
    y={}
    for v in [a]+sorted(V-{a},reverse=reverse):
        loss=value-opt(graph.subgraph(V-{v}))
        assert loss>=0
        y[v]=loss
        for u in graph[v]:graph[v][u]['weight']-=loss
        value-=loss
    assert opt(graph)==value
    pred={a:big-phase*(d-lam-1), b:phase*(d-lam-1)}
    pred.update({v:(d if phase else lam) for v in S-{a}})
    pred.update({v:phase*(d-lam) for v in T-{b}})
    pred.update({c(i):d-phi(i)-(3*lam//2 if i%2==0 else 0) if phase else lam for i in range(L)})
    assert y==pred,(y,pred)
    sizes=Counter()
    levels=sorted({w for u,v,w in graph.edges(data='weight') if w>0})
    last=0
    for h in levels:
        g=nx.Graph()
        g.add_edges_from((u,v) for u,v,w in graph.edges(data='weight') if w>=h)
        for group in nx.connected_components(g):
            X=frozenset(group)
            if len(X)>n//2:X=V-X
            sizes[X]+=h-last
        last=h
    assert set(sizes)<={T,S,frozenset({a})}
    assert sizes[T]==(lam//2 if phase else 2*lam)
    assert sizes[S]==(3*lam//2 if phase else 0)
    print('n',n,'m',m,'lambda',lam,'D',d,'phase',phase,'twice price (S,T)',sizes[S],sizes[T])
if __name__=='__main__':
    for lam,m,d in [(2,5,6),(4,5,10),(6,7,15)]:
        for phase in (0,1):
            run(lam,m,d,phase)
            run(lam,m,d,phase,True)
