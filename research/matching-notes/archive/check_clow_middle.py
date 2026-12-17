"""Directly replay the clows and their time schedules. Python >=3.9."""
from collections import Counter
from itertools import product
from random import Random


def pairs(seq):
    return zip(seq, seq[1:] + seq[:1])


def graph(N):
    a = {}
    v = 0
    for j, i in product(range(2*N), range(4)):
        a[j, i] = list(range(v, v + 1 + (j*i) % 2))
        v += len(a[j, i])
    L = v
    edge = set()
    for (j, i), chain in a.items():
        edge.update(zip(chain, chain[1:]))
        for s in (-1, 1):
            edge.add((chain[-1], a[j, (i+s) % 4][0]))
            if i == 2:
                edge.add((chain[0], a[(j+s) % (2*N), 0][0]))
    assert v == 10*N and len(edge) == 22*N
    out = {}
    paths = []
    for j in (0, 1):
        x = a[j, 0][0]
        out[x] = v
        v += 1
        for _ in range(2-j):
            paths.append((x, [x] + list(range(v, v+L)) + [out[x]]))
            v += L
    E = {(out.get(x, x), y) for x,y in edge}
    E.update(out.items())
    for _, path in paths:
        E.update(zip(path, path[1:]))
    assert v == 4*L+2
    return a, out, paths, E


def check_no(N, a):
    # A cycle crossing blocks leaves >=1 unused in each of >=2 blocks.
    # Independent check of the absence of one-deletion covers by matching.
    import networkx as nx
    H=nx.Graph()
    for (j,i), z in a.items():
        for x,y in zip(z,z[1:]):
            H.add_edge(x,~y)
        for s in (-1,1):
            H.add_edge(z[-1],~a[j,(i+s)%4][0])
            if i==2:
                H.add_edge(z[-1],~a[(j+s)%(2*N),0][0])
    V=set(range(10*N))
    for x in V:
        T=H.subgraph(set(H)-{x,~x})
        assert len(nx.bipartite.maximum_matching(T,top_nodes=V-{x})) < len(T)
    assert not any(u+c+h*10*N==20*N+1 for c in range(3)
                   for h in range(c+1) for u in range(10*N+1)
                   if u!=10*N-1 and u>=c and (u<10*N or c==2))


def clows(N, a, out, paths, idx, S):
    def walk(*ids):
        return [x for key in ids for x in chains[key]]
    for q in (0,1,2,2):
        chains=a.copy()
        first={x:[x,y] for x,y in out.items()}
        first[paths[q][0]]=paths[q][1]
        for j in range(2):
            chains[j,0]=first[a[j,0][0]]
        skip={0,1}|{j for (j,_),z in chains.items() if S.intersection(z)}
        for r in range(2*N):
            cross={r,(r+1)%(2*N)}
            i,j=sorted(cross,key=lambda v:v%2)
            u,v=sorted(set(range(0,2*N,2))-cross-skip)[:2]
            w=min(set(range(1,2*N,2))-cross-skip)
            for (P,Q),k in product(((u,()),(v,(w,)),(w,(u,v))),(0,1)):
                W=[]
                if P==u:
                    W.append(walk(*[(b,i0) for b in (i,j) for i0 in (0,1+2*k,2)]))
                for b in range(2*N):
                    if P==u and b in cross:
                        continue
                    if b==P or b in Q:
                        h=min(range(4),key=lambda t:min(idx[x] for x in chains[b,t]))
                        ids=(0,-1,-2,-3,-2,-1) if b==P else (0,1)
                        W.append(walk(*[(b,(h+t)%4) for t in ids]))
                    else:
                        for t in (k,k+2):
                            W.append(walk((b,t),(b,(t+1)%4)))
                C=[]
                for z in W:
                    p=z.index(min(z,key=idx.get))
                    C.append(z[p:]+z[:p])
                yield sorted(C,key=lambda z:-idx[z[0]])


def replay(C, idx, m, k):
    jump={}
    r=0
    for W in C:
        p=idx[W[0]]
        for x,y in pairs(W):
            assert p+r not in jump and p+r < m
            jump[p+r]=(idx[x],idx[y])
            r+=1
    assert r==k
    # Bit i =1 for actual occupation after the previous step at position i.
    z=0
    mask=(1<<m)-1
    for t in range(m+1):
        if t!=k:
            assert not z & 1
            z |= 1
        if t==m:
            assert z==mask
            return
        if t in jump:
            x,y=jump[t]
            assert (z>>x)&1
            z^=1<<x
        z=((z<<1)&mask)|(z>>(m-1))
        if t in jump:
            assert not (z>>y)&1
            z|=1<<y


def run(N,seed):
    rng=Random(seed)
    n=40*N+2
    k=n//2
    a,out,paths,E=graph(N)
    check_no(N,a)
    ref=None
    total=nr=0
    for trial in range(4):
        order=list(range(n))
        rng.shuffle(order)
        m=0
        pos={}
        for x in order:
            pos[x]=m
            m+=(k+1)*rng.choice((1,1,2))
        root=pos[order[0]]+(trial%2)
        idx={x:(p-root)%m for x,p in pos.items()}
        S=set(rng.sample(range(n),N-5))
        for sign in (1,-1):
            index={x:(sign*i)%m for x,i in idx.items()}
            counts=Counter()
            for h,C in enumerate(clows(N,a,out,paths,index,S),1):
                assert sum(map(len,C))==k
                assert len({W[0] for W in C})==len(C)
                for W in C:
                    assert all(index[W[0]]<index[x] for x in W[1:])
                    counts.update(pairs(W))
                used=[x for W in C for x in W if x in S]
                assert len(used)==len(set(used))
                total+=1
                if h in (1,19,24*N+4,48*N):
                    # Reverse actual walks if testing the reversed arc graph.
                    Z=C if sign==1 else [W[:1]+W[:0:-1] for W in C]
                    replay(Z,index,m,k)
                    nr+=1
            assert h==48*N and set(counts)==E
            if ref is None:
                ref=counts
            assert ref==counts
            for x in range(n):
                assert sum(counts[x,y] for y in range(n))<=h
            for j,(_,path) in enumerate(paths):
                assert all(counts[e]==h//(4 if j<2 else 2) for e in zip(path,path[1:]))
    print(N,n,k,total,nr,len(E),min(ref.values()),max(ref.values()))


if __name__=='__main__':
    for i in (6,9,12):
        run(i,20261215+i)
