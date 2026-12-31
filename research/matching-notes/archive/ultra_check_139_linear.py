"""Round 139. Generate two edge-disjoint odd Hamilton cycles.
No imports from the reviewed algorithms. The local check covers all pairs of
directed forward crossing states, not only those used by the example cycle.
"""
from collections import deque
from itertools import product

A,B=0,1

def build(h,n):
    assert h>=8 and n>=3 and n%2
    p=16*h+5
    t=8*h+2
    D=p*n
    lists=[[0,t,p-1],sorted([*range(1,p,4),t+1]),
           [x for x in range(2,p-1,2) if x!=t],
           [x for x in range(3,p,4) if x!=t+1]]
    assert sorted(sum(lists,[]))==list(range(p))
    succ={}
    for i in range(n):
        for j,S in enumerate(lists):
            for x,y in zip(S,S[1:]):succ[p*i+x]=p*i+y
            succ[p*i+S[-1]]=(p*(i+1)+lists[(j+1)%4][0])%D
    order=[]
    x=0
    for _ in range(D):
        order.append(x)
        x=succ[x]
    assert x==0 and len(set(order))==D
    assert all((y-x)%D in (2,4,6,8,t) for x,y in succ.items())
    adj=[[(i-1)%D,(i+1)%D] for i in range(D)]
    pred={y:x for x,y in succ.items()}
    adj=[adj,[[succ[x],pred[x]] for x in range(D)]]
    return p,t,order,adj

def templates(h,p,t):
    simple=[1,5,4,6,7]
    for jump in [4]*(h-1)+[8]+[4]*(h-1):
        u=simple[-1]+jump
        simple.extend([u,u+1,u+3,u+4])
    assert simple[-1]==p-2
    simple.extend([p,p+1])
    short=[0,t,t-1,t+1,t,p-1]
    entry={(0,B):[0],(1,A):[1,0],(2,A):[2,1,5,4,6,5,1,0],
           (3,A):[3,2,4,5,1,0],(0,A):[0,1,5,4,6,5,1,0]}
    r=p-1
    exit={(r-x,1-c):[r-v for v in reversed(path)] for (x,c),path in entry.items()}
    return simple,short,entry,exit

def check_path(adj,path,color):
    for u,v in zip(path,path[1:]):
        assert v in adj[color][u],(u,v,color)
        color^=1
    return color

def repeat(path,p,n):
    assert path[-1]==path[0]+p
    return [(x+p*i)%(n*p) for i in range(n) for x in path[:-1]]+[path[0]]

def shortest_odd_walk(adj,p):
    # Translation by p and reversal allow one representative per residue,
    # always starting with an A edge.
    D=len(adj[A])
    best=4*D
    for u in range(p):
        q=deque([(u,0)])
        seen={(u,0)}
        while q:
            v,d=q.popleft()
            if d>=best:break
            if v==u and d%4==2:
                best=d
                break
            for x in adj[d%2][v]:
                state=(x,(d+1)%4)
                if state not in seen:
                    seen.add(state)
                    q.append((x,d+1))
    return best//2

def test(h,n,bfs):
    p,t,order,adj=build(h,n)
    D=len(order)
    simple,short,entry,exit=templates(h,p,t)
    out={(x,c,y-p) for x in range(p) for c in (A,B) for y in adj[c][x] if p<=y<2*p}
    assert len(out)==5
    assert {(x,c) for x,c,_ in out}==set(exit)
    assert {(y,1-c) for _,c,y in out}==set(entry)
    long_edges=[(x,y) for x in range(p) for y in adj[B][x] if x+4<y<p]
    assert sorted(long_edges)==sorted([(0,t),(t,p-1),(t-3,t+5)])
    L=3*h-1
    assert L+3*((L+1)//2)+t < min(x for x,c in exit)-max(x for x,c in entry)
    for (x,c),(y,d) in product(entry,exit):
        path=entry[x,c]+short[1:]+exit[y,d][1:]
        assert path[0]==x and path[-1]==y and all(0<=v<p for v in path)
        assert len(path)-1<=19 and path.count(t)==2
        assert check_path(adj,path,c)==d
        assert sum((c^i%2)==A for i in range(len(path)-1))%2==(y-x)%2
    P=repeat(simple,p,n)
    W=repeat(short+[p],p,n)
    assert check_path(adj,P,B)==B and check_path(adj,W,B)==B
    assert len(set(P))==len(P)-1==2*(4*h+1)*n
    assert len(set(W))<len(W)-1==6*n
    if bfs:assert shortest_odd_walk(adj,p)==3*n
    print("h n D w g_lower g_upper BFS",h,n,D,3*n,(((3*h+1)*n+1)//2)|1,(4*h+1)*n,bfs)

if __name__=="__main__":
    for h,n in [(8,3),(9,5),(10,7),(11,9),(24,3),(41,11),(89,63),(137,137)]:
        test(h,n,h<=24)

