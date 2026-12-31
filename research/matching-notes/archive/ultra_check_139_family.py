"""Two edge-disjoint Hamilton cycles trapping local odd-walk tests.
Vertices are pairs (letter, index). 'L' and 'R' are on the short simple target.
"""
from collections import defaultdict,deque
from math import comb
from itertools import combinations

def e(x,y):
    return frozenset((x,y))
def cycle(C):
    return {e(v,w) for v,w in zip(C,C[1:]+C[:1])}
def chains(V,E):
    G=defaultdict(list)
    for x,y in E:G[x].append(y);G[y].append(x)
    left=set(V);out=[]
    for x in V:
        if x in left and len(G[x])<=1:
            part=[]
            while x in left:
                left.remove(x);part.append(x)
                cand=[y for y in G[x] if y in left]
                if not cand:break
                assert len(cand)==1
                x=cand[0]
            out.append(part)
    assert not left
    return out

def finish(parts1,parts2,limit):
    assert len(parts1)==len(parts2) and len(parts1)%2==1
    a=len(parts1)//2;L=(a+1)*limit
    def ring(X,Y,parts):
        seq=[]
        for i in range(L):seq.extend([(X,i),(Y,(i-a)%L)])
        out=[];h=0
        for x,y in zip(seq,seq[1:]+seq[:1]):
            out.append(x)
            i,j=(x[1],y[1]) if x[0]==X else (y[1],x[1])
            if j>i:
                out.extend(parts[h]);h+=1
        assert h==len(parts)
        return out
    return ring('U','V',parts1),ring('V','U',parts2)

def build(H):
    n=12*H+1
    l=lambda i:('L',i%n)
    r=lambda i:('R',i%n)
    core=[v for i in range(n) for v in (l(i),r(i))]
    A={e(r(i),l(i+1)) for i in range(n)}
    B={e(l(i),r(i)) for i in range(n)}
    plus=[12*h+8 for h in range(H)]
    minus=[12*h+2 for h in range(H)]
    E=[e(r(i),r(i+2)) for i in plus]
    O=[e(l(j),l(j+1)) for j in minus]
    dummy=[('F',i) for i in range(2*H+3)]
    PA=chains(core,A|set(E)|set(O))+[dummy[:2]]+[[x] for x in dummy[2:]]
    PB=chains(core,B)+[dummy[1:],[dummy[0]]]
    assert len(PA)==len(PB)==n+2
    a,b=finish(PA,PB,2*n)
    return n,core,A,B,E,O,a,b

def graph(a,b):
    assert set(a)==set(b) and len(a)==len(set(a))==len(b) and len(a)%2
    A,B=cycle(a),cycle(b)
    assert A.isdisjoint(B)
    adj={}
    for c,F in enumerate((A,B)):
        for x,y in F:
            adj.setdefault((x,c),[]).append(y)
            adj.setdefault((y,c),[]).append(x)
    return adj,A,B
def isolate(adj):
    aux=lambda x:x[0] in ('U','V')
    V={x for x,c in adj}
    todo=deque();seen=set()
    for x in V:
        if aux(x):continue
        for c in range(2):
            for y in adj[x,c]:
                if aux(y):
                    todo.append((y,1-c,1));seen.add((y,1-c))
    shortest=None
    while todo:
        x,c,d=todo.popleft()
        for y in adj[x,c]:
            if not aux(y):shortest=d+1;break
            if (y,1-c) not in seen:
                todo.append((y,1-c,d+1));seen.add((y,1-c))
        if shortest is not None:break
    # Kahn ordering checks auxiliary-only alternating circuits.
    deg={(x,c):0 for x,c in adj if aux(x)}
    for x,c in deg:
        for y in adj[x,c]:
            if aux(y):deg[y,1-c]+=1
    heads=[v for v in deg if not deg[v]]
    ct=0
    while heads:
        x,c=heads.pop();ct+=1
        for y in adj[x,c]:
            if aux(y):
                deg[y,1-c]-=1
                if not deg[y,1-c]:heads.append((y,1-c))
    assert ct==len(deg)
    return shortest

def walk(n,j,i):
    # Return vertex list with the first label repeated at the end.
    L=lambda x:('L',x%n)
    R=lambda x:('R',x%n)
    W=[L(j),L(j+1),R(j+1)]
    for h in range(j+1,i):W.extend([L(h+1),R(h+1)])
    W.extend([R(i+2),L(i+2)])
    for h in range(i+2,j,-1):W.extend([R(h-1),L(h-1)])
    return W

def shortest_core(n,core,A,B,E,O):
    adj=defaultdict(list)
    for c,edges in enumerate((A|set(E)|set(O),B)):
        for x,y in edges:
            adj[x,c].append(y);adj[y,c].append(x)
    found=set()
    for x in core:
        stack=[(x,0,(x,))]
        while stack:
            v,c,path=stack.pop()
            for y in adj[v,c]:
                if y==x:
                    if c==1:found.add(len(path)//2)
                elif y not in path:
                    stack.append((y,1-c,path+(y,)))
    assert found=={n}
    # Breadth-first search on (vertex,next edge phase mod 4), repeats allowed.
    best=n
    for x in core:
        todo=deque([(x,0,0)]);seen={(x,0)}
        while todo:
            v,c,d=todo.popleft()
            if v==x and c==2:
                best=min(best,d//2);break
            for y in adj[v,c%2]:
                state=(y,(c+1)%4)
                if state not in seen:todo.append((*state,d+1));seen.add(state)
    return best

def test(H,c):
    n,core,A,B,E,O,a,b=build(H)
    adj,X,Y=graph(a,b)
    assert A|set(E)|set(O)<=X and B<=Y
    assert len(a)==2*n*(n+3)+2*n+2*H+3
    core_set=set(core)
    assert {uv for uv in X if uv<=core_set}==A|set(E)|set(O)
    assert {uv for uv in Y if uv<=core_set}==B
    lag=isolate(adj)
    assert lag>2*n
    w=shortest_core(n,core,A,B,E,O)
    certs={v:[] for v in core}
    for i in range(8,n-1,12):
        for j in range(2,n-1,12):
            end=i if i>j else i+n
            W=walk(n,j,end)
            d=(len(W)-1)//2
            assert W[0]==W[-1] and d==2*(end-j)+3 and d%2
            if d>=n:continue
            used=[e(x,y) for x,y in zip(W,W[1:])]
            assert all(z in (X if l%2==0 else Y) for l,z in enumerate(used))
            assert len(set(W))<len(W)-1
            extras=frozenset(set(used)-(A|B));assert len(extras)==2
            for v in set(W):certs[v].append(extras)
    if c>=0:
        for f in range(c+1):
            for banned in combinations(E+O,f):
                for v in core:
                    assert any(x.isdisjoint(banned) for x in certs[v])
    print("H, D, shortest auxiliary crossing, g, w, bans",H,len(a),lag,n,w,c)

if __name__=='__main__':
    for H,c in ((1,-1),(2,-1),(6,0),(12,1),(18,2)):test(H,c)

