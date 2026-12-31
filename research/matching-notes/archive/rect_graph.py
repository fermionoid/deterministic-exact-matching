from check_rect_price import parse
from check_tree_cycle import all_pm
import networkx as nx
def graph(L):
    d=2*sum(map(len,L))
    H=nx.cycle_graph(d);E=[(i,(i+1)%d) for i in range(d)]
    u=d
    for A in L:
        if len(A)==1:E.append(A[0]);continue
        E.append((u,u+1))
        for x,y in A:E.extend([(x,u),(y,u+1)])
        u+=2
    H.add_edges_from(E)
    return H,E,d
def analyze(L):
    H,E,d=graph(L)
    print(H,len(E),d,nx.node_connectivity(H),nx.edge_connectivity(H))
    answers=list(all_pm(len(H),[(u,v,0,0) for u,v in E]))
    print('truth',len(answers))
    cuts=set()
    for s in range(1,1<<len(H)-1):
        if bin(s).count('1')<2:continue
        A=[i for i,(u,v) in enumerate(E) if (s>>u^s>>v)&1]
        if len(A)<=3:
            print('small cut', [i for i in range(len(H)) if s>>i&1],A)
    for j,(w,p,F) in enumerate(answers):
        Q=nx.Graph(H)
        Q.remove_edges_from(E[i] for i in F)
        T=list(nx.connected_components(Q))
        print(j,[len(C) for C in T], sorted(set(range(len(H)))-set(v for i in F if i<d for v in E[i]) -set(range(d,len(H)))))
if __name__=='__main__':
    L=(((3,13),), ((4, 11),), ((6, 10),), ((1, 5), (7, 9)), ((0, 2), (8, 12)))
    analyze(L)
