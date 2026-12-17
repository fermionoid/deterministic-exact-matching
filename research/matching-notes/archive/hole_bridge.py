"""Two-hole bridge experiment. Small graphs only. Costs and labels independent."""
from itertools import combinations
from collections import defaultdict
from paired_minors_search import Case
from functools import lru_cache

def order(G):
    """For sparse graphs the smallest degree heuristic limits states."""
    n=max(max(i,j) for i,j,c in G)+1
    inside=[[] for _ in range(n)]
    for e,(u,v,c) in enumerate(G):
        inside[u].append((v,c,e))
        inside[v].append((u,c,e))
    @lru_cache(None)
    def value(rem):
        if not rem:return 0
        h=min((sum(1 for v,c,e in adj if rem>>v&1),u) for u,adj in enumerate(inside) if rem>>u&1)[1]
        out=None
        for v,c,e in inside[h]:
            if rem>>v&1:
                v0=value(rem^(1<<v)^(1<<h))
                if v0 is not None and (out is None or v0+c<out):out=v0+c
        return out
    def holes(omit):
        return value(((1<<n)-1)^sum(1<<k for k in omit))
    return n,holes

def blocks(graph,s,t):
    """Nodes of simple s-t paths, in the ordinary bipartite graph."""
    import networkx as nx
    g=nx.Graph()
    g.add_nodes_from([s,t])
    g.add_edges_from((u,v) for u in graph for v,b,e in graph[u])
    g.add_edge(s,t)
    return next((set(b) for b in nx.biconnected_components(g) if s in b and t in b),set())

def check(E,labels,X,T,bicon=True,verbose=False,alternating=True):
    # X a list of matching edge numbers, T total cost of X plus budget.
    n,val=order(E)
    active=set(range(len(E)))
    ans=[]
    for f in X:
        for r,i in [E[f][:2],E[f][1::-1]]:
            for e,(u,v,c) in enumerate(E):
                if r not in (u,v) or e in X:continue
                j=u^v^r
                if i==j:continue
                lim=T-c-E[f][2]
                h={k:val([r,k]) for k in range(n) if k!=r}
                t={l:val([r,i,j,l]) for l in range(n) if l not in (r,i,j)}
                if h[i] is None or h[j] is None or h[i]+h[j]>lim:continue
                graph=defaultdict(list)
                for a,(u1,v1,w) in enumerate(E):
                    for k,l in [(u1,v1),(v1,u1)]:
                        if h.get(k) is None or t.get(l) is None:continue
                        if h[k]+t[l]+w>lim:continue
                        if not alternating or a not in X:
                            graph[k].append((n+l,(labels>>a)&1,a))
                        if not alternating or a in X:
                            graph[n+l].append((k,(labels>>a)&1,a))
                allow=blocks(graph,i,j) if bicon else set(range(2*n))
                target=1^(labels>>f&1)^(labels>>e&1)
                Q=[(i,0)]
                prev={(i,0):None}
                for node,b in Q:
                    for v1,p,a in graph[node]:
                        key=(v1,b^p)
                        if v1 in allow and key not in prev:
                            Q.append(key)
                            prev[key]=(node,b,a)
                if (j,target) in prev:
                    now=(j,target)
                    path=[]
                    while prev[now] is not None:
                        x,y,a=prev[now]
                        path.append(a)
                        now=x,y
                    ans.append((r,f,e,list(reversed(path))))
                    if verbose:print(r,f,e,ans[-1][-1])
    return ans

def run_case(n,E,labels,T,verbose=False):
    from twisted_ports import optimal
    X=optimal(n,E)
    a=sum(E[e][2] for e in X)
    while True:
        good=check(E,labels,X,a+T,verbose=verbose)
        ok={(v,e) for v,f,e,path in good}
        keep=[e for e,(u,v,c) in enumerate(E) if e in X or (v,e) in ok and (u,e) in ok]
        if len(keep)==len(X):
            return False
        if len(keep)==len(E):
            return True
        E=[E[e] for e in keep]
        X=tuple(i for i,e in enumerate(keep) if e in X)
        labels=sum((labels>>e&1)<<i for i,e in enumerate(keep))

if __name__=='__main__':
    from defect_orientation import load_case_04
    z,s=load_case_04()
    P=[(i,i+5,0) for i in range(5)]+[(i,(i+1)%5,1) for i in range(5)]+[(i+5,(i+2)%5+5,0) for i in range(5)]
    for E,bits,ts in [(P,992,[1,2,3,4,5]),(z.E,s,[-6,-2,-1,0,1])]:
        n=max(max(i,j) for i,j,c in E)+1
        for t in ts:
            print(n,t,run_case(n,E,bits,t),flush=True)
