"""Reduction with private red edges. Input is loopless and has a perfect matching.

Vertices are numbered from zero. For the bipartite variant supply a 0/1 list
coloring the input. Each edge is (p,q,w), w=0 or 1. Returns the new order,
edge list, the target shift, input-edge -> output-edge identifier, and
bipartition (or None). Captured edge identifiers project any top-band matching.
"""
from collections import defaultdict


def reduce_graph(order,edges,side=None,split=True):
    if order<=0 or order%2:
        raise ValueError("input should be nonempty of even order")
    deg=[0]*order
    for u,v,w in edges:
        if u==v or w not in (0,1) or side is not None and side[u]==side[v]:
            raise ValueError("bad edge or bipartition")
        deg[u]+=1
        deg[v]+=1
    if not min(deg):
        raise ValueError("isolated vertex")
    owners=[]
    expanded=[]
    indices=[]
    pre=None if side is None else []
    for v,a in enumerate(deg):
        s=len(owners)
        owners.extend([v]*(2*a-1))
        if pre is not None:
            pre.extend(side[v]^(i&1) for i in range(2*a-1))
        expanded.extend((j,j+1,0,None) for j in range(s,s+2*a-2))
        indices.append(s)
    for i,(u,v,w) in enumerate(edges):
        expanded.append((indices[u],indices[v],w,i))
        indices[u]+=2
        indices[v]+=2
    n=len(owners)
    out=[]
    colors=[]
    redmap=[None]*len(edges)

    def point(color):
        colors.append(color)
        return len(colors)-1

    def link(i,j,w=0):
        assert i!=j and (side is None or colors[i]!=colors[j])
        out.append((i,j,w))
        return len(out)-1

    def label(b):
        left=point(b)
        right=point(b^1)
        u=point(b^1)
        v=point(b)
        link(left,u)
        link(right,v)
        return left,right,link(u,v,1)

    def unit(b):
        p=point(b^1)
        q=point(b)
        a,r,_=label(b)
        l,z,_=label(b)
        link(a,p)
        link(l,p)
        link(r,q)
        link(z,q)
        link(p,q)
        return a,z

    h=1+sum(w for u,v,w in edges)
    shift=4*n*h

    def segment(b):
        a,r=unit(b)
        for _ in range(1,h):
            l,z=unit(b)
            link(r,l)
            r=z
        return a,r

    aux=[[],[]]
    main=[]
    gates=[]
    for i in range(n):
        b=pre[i] if pre is not None else int(i>=n//2)
        a,t=segment(b)
        s,m=segment(b)
        aux[b].append(a)
        main.append(m)
        x=point(b)
        y=point(b^1)
        gates.append((x,y))
        link(t,x)
        link(x,y)
        link(y,s)
    if len(aux[0])!=len(aux[1]):
        raise ValueError("unbalanced bipartition")
    for u,v in zip(*aux):
        link(u,v)

    incident=defaultdict(list)
    for j,(i,z,w,orig) in enumerate(expanded):
        incident[i].append(j)
        incident[z].append(j)
    socket={}
    for i,m in enumerate(main):
        options=incident[i]
        if not split or len(options)==1:
            for j in options:
                socket[i,j]=m
        else:
            r=m
            for j in options[:-1]:
                l,z=point(colors[m]^1),point(colors[m])
                link(r,l)
                link(l,z)
                socket[i,j]=z
                r=z
            socket[i,options[-1]]=r

    for j,(i,z,w,orig) in enumerate(expanded):
        u,v=socket[i,j],socket[z,j]
        if not w:
            e=link(u,v)
            if orig is not None:
                redmap[orig]=e
        else:
            x,y=gates[i]
            l,r,e=label(colors[x]^1)
            link(x,l)
            link(y,r)
            link(r,u)
            link(l,v)
            redmap[orig]=e
    assert None not in redmap
    return len(colors),out,shift,redmap,colors if side is not None else None
