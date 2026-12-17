"""Vertex separators and the binary leaf tree in blue_width.md. No dependencies."""
from itertools import product
from collections import deque


def cut(H,G,R,S,limit):
    """Find a vertex cut in H of size <=limit, disjoint from R and S."""
    sink=-2
    source=-1
    rem={s:{} for s in [source,sink]}
    for i in H:
        rem[2*i]={}
        rem[2*i+1]={}

    def arc(a,b,c):
        rem[a][b]=c
        rem[b][a]=0

    big=limit+1
    for i in H:
        arc(2*i,2*i+1,big if i in R or i in S else 1)
        for j in G[i]&H:
            arc(2*i+1,2*j,big)
    for i in R:
        arc(source,2*i,big)
    for j in S:
        arc(2*j+1,sink,big)
    for _ in range(big):
        q=deque([source])
        par={source:None}
        while q and sink not in par:
            a=q.popleft()
            for b,c in rem[a].items():
                if c and b not in par:
                    par[b]=a
                    q.append(b)
        if sink not in par:
            return {i for i in H if 2*i in par and 2*i+1 not in par}
        w=sink
        while w!=source:
            v=par[w]
            rem[v][w]-=1
            rem[w][v]+=1
            w=v
    return None


def separation(H,G,W,b):
    if not any(G[i]&H for i in H):
        return set()
    for word in product((1,2,0),repeat=len(W)):
        if word.count(0)>b or max(word.count(1),word.count(2))*3>2*len(W):
            continue
        z,r,s=({v for v,c in zip(W,word) if c==j} for j in range(3))
        plus=cut(H-z,G,r,s,b-len(z))
        if plus is not None:
            return z|plus
    return None


def decompose(G,b):
    """Rooted list of (bag,parent), width <=4*b. Guaranteed for tw < b."""
    bound=3*b+1
    todo=[(set(range(len(G))),set(),-1)]
    bags=[]
    while todo:
        H,S,parent=todo.pop()
        if len(H)<=bound:
            bags.append((H,parent))
            continue
        W=S|set(sorted(H-S)[:bound-len(S)])
        X=separation(H,G,sorted(W),b)
        if X is None:
            return None
        i=len(bags)
        bags.append((W|X,parent))
        pool=H-X
        while pool:
            u=pool.pop()
            C={u}
            todo2=[u]
            while todo2:
                v=todo2.pop()
                nxt=pool&G[v]
                C.update(nxt)
                pool-=nxt
                todo2.extend(nxt)
            if C-W:
                todo.append((C|X,(C&W)|X,i))
    return bags


def leaf_tree(n,blue):
    """Returns nested pairs of leaf indices. Leaves len(blue)+i mark i."""
    G=[set() for _ in range(n)]
    for i,j in blue:
        G[i].add(j)
        G[j].add(i)
    for b in range(1,n+2):
        bags=decompose(G,b)
        if bags is not None:
            break
    nodes=[[] for _ in bags]
    for e,(i,j) in enumerate(blue):
        nodes[next(a for a,(B,_) in enumerate(bags) if i in B and j in B)].append(e)
    for i in range(n):
        nodes[next(a for a,(B,_) in enumerate(bags) if i in B)].append(len(blue)+i)
    children=[None]*(n+len(blue))
    size=[1]*len(children)
    for a in reversed(range(len(bags))):
        if not nodes[a]: continue
        root=nodes[a][0]
        for i in nodes[a][1:]:
            if size[i]>size[root]:
                root,i=i,root
            children.append((root,i))
            size.append(size[root]+size[i])
            root=len(children)-1
        if bags[a][1]!=-1:
            nodes[bags[a][1]].append(root)

    # Resolve every light subtree before the heavy path containing its parent.
    paths=[]
    todo=[root]
    while todo:
        top=v=todo.pop()
        lights=[]
        while children[v] is not None:
            v,w=children[v]
            lights.append(w)
        todo.extend(lights)
        paths.append((top,lights,v))
    built={}
    for top,lights,leaf in reversed(paths):
        seq=[built[w] for w in lights]+[leaf]
        todo=[(0,len(seq))]
        out=[]
        while todo:
            lo,hi=todo.pop()
            if lo<0:
                right=out.pop()
                out.append((out.pop(),right))
            elif hi-lo==1:
                out.append(seq[lo])
            else:
                mid=(lo+hi)//2
                todo.extend(((-1,-1),(mid,hi),(lo,mid)))
        built[top]=out.pop()
    return built[root]
