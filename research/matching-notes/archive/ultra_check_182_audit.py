"""Reconstruct and test the three-tour construction using only the mathematical description."""
from random import Random
from collections import Counter
from itertools import combinations
from math import comb

def mate(E):
    D={}
    for a,b in E:
        assert a!=b and a not in D and b not in D
        D[a]=b;D[b]=a
    return D

def paths(V,H,I):
    # Use component exploration, rejecting a cycle even if not incident to a free endpoint.
    left=set(V);parts=[]
    for x in V:
        if x in I or x not in left:continue
        row=[];v=x
        while True:
            for w in (v,H[v]):
                left.remove(w);row.append(w)
            if row[-1] not in I:break
            v=I[row[-1]]
        parts.append(row)
    assert not left
    return parts

def sign(M,side):
    L=sorted(x for x in M if not side[x])
    assert all(side[M[x]]!=side[x] for x in M)
    bit=0;sgn=1
    for x in L:
        y=M[x]
        if (bit>>y).bit_count()&1:sgn=-sgn
        bit|=1<<y
    return sgn

def splice(H,x,y):
    a,b=H.pop(x),H.pop(y)
    assert a!=y and b!=x
    H[a]=b;H[b]=a

def enumerate_core(W,flist):
    # Exact cover by edges, branch at lowest current degree and iteratively peel leaves.
    adj={v:set() for v in W}
    for i,(a,b,c) in enumerate(flist):
        adj[a].add(i);adj[b].add(i)
    def gen(U,X):
        while U:
            best=None
            for a in U:
                options=[i for i in adj[a] if (flist[i][0]^flist[i][1]^a) in U]
                if not options:return
                if best is None or len(options)<len(best):best=options
                if len(best)==1:break
            if len(best)>1:
                for i in best:
                    u,v,c=flist[i]
                    yield from gen(U-{u,v},X+[i])
                return
            i,=best
            u,v,c=flist[i];U.remove(u);U.remove(v);X.append(i)
        yield X
    yield from gen(set(W),[])

def check(edges,N,bip,seed=0):
    rng=Random(seed);edges=list(edges)
    if len(edges)%2==0:
        edges.append((2*N,2*N+1,0));N+=1
    m=len(edges)
    deg=Counter(u for a,b,c in edges for u in (a,b))
    assert len(deg)==2*N
    q=max(N+1,2*max(deg.values())+2);T=(2*q+4)*N
    k=N*(4*q+3);p=k-m
    assert p>=N+2
    V0=list(range(2*N));L=4*T+7;bcut=2*T+2
    order=V0[:]
    if bip:
        assert all((a^b)&1 for a,b,c in edges)
        A=order[::2];B=order[1::2];rng.shuffle(B)
        groups=list(zip(A,B))
    else:
        rng.shuffle(order);groups=list(zip(order[::2],order[1::2]))
    side=[]
    def new(s):
        side.append(s);return len(side)-1
    D=[];F=[];G=[];X={};Y={};Z={}
    for v in V0:
        X[v]=[new(v%2) for _ in range(2*q+1)]
        Y[v]=[new(1-v%2) for _ in range(2*q+1)]
        Z[v]=new(1-v%2)
        D+=list(zip(X[v],Y[v]))
        G+=list(zip([Z[v]]+Y[v][:-1],X[v]))
    G.extend((Y[a][-1],Y[b][-1]) for a,b in groups)
    used=[set() for _ in V0]
    for a,b,c in edges:
        cand=[x for x in range(1,q+1) if x not in used[a] and q+c-x not in used[b]]
        x=rng.choice(cand);y=q+c-x
        used[a].add(x);used[b].add(y)
        F.append((X[a][2*q-2*x],X[b][2*q-2*y]))
    assert len(side)==2*k
    V=range(2*k)
    red=paths(V,mate(G),mate(F))
    assert len(red)==p and all(len(C) in (2,4) for C in red)
    rng.shuffle(red)
    for P in red:
        if side[P[0]] if bip else rng.randrange(2):P.reverse()
    blocks=[];gates=set()
    for j in range(p):
        E=[];O=[]
        for i in range(L):E.append(new(0));O.append(new(1))
        blocks.append((E,O))
        G+=list(zip(E,O))
        F+=list(zip([red[j][-1]]+O,E+[red[(j+1)%p][0]]))
        D.extend((x,y) for i,(x,y) in enumerate(zip(E,O[1:]+O[:1])) if i!=bcut)
        gates.update([E[bcut],O[bcut+1]])
    K=k+p*L
    assert len(side)==2*K and K%2==1
    V=range(2*K)
    D0=mate(D);F0=mate(F);G0=mate(G)
    P,Q=[mate((row[0],row[-1]) for row in paths(V,H,D0)) for H in (G0,F0)]
    assert set(P)==set(Q)==set(Z.values())|gates
    if bip:assert sign(F0,side)==sign(G0,side) and sign(P,side)==sign(Q,side)
    todo=list(Z.values());rng.shuffle(todo)
    added=[]
    while len(P)>2:
        x=todo.pop() if todo else rng.choice(list(P))
        opt=[y for y in P if y in gates and y not in (x,P[x],Q[x]) and (not bip or side[y]!=side[x])]
        if bip and len(P)==4:assert P==Q
        y=rng.choice(opt)
        splice(P,x,y);splice(Q,x,y)
        if bip:assert sign(P,side)==sign(Q,side)
        added.append((x,y))
    x,y=P.keys();assert Q==P
    added.append((x,y))
    assert all(u in gates or v in gates for u,v in added)
    D.extend(added);blue=mate(D)
    for A,B in combinations([blue,F0,G0],2):
        assert len(A)==len(B)==2*K
        S=set();x=0
        while x not in S:
            S.add(x);y=A[x]
            assert y not in S
            S.add(y);x=B[y]
        assert x==0 and len(S)==2*K
    if bip:assert all(side[a]!=side[b] for a,b in D+F+G)
    # A real alternating cycle is a directed closed walk in the red-blue transition graph.
    R2=[(blue[F0[x]],blue[G0[x]]) for x in V]
    # Walk from every modified block endpoint. No new matching edge nor any exit can occur.
    front=gates
    for j in range(T):
        assert all(y>=2*k and y not in gates for x in front for y in (F0[x],G0[x]))
        front={y for x in front for y in R2[x]}
        assert all(y>=2*k and y not in gates for y in front)
    # Other cycles cannot use a new edge. Inspect actual internal blue-red transitions.
    for E,O in blocks:
        idx={x:i for i,x in enumerate(E)}
        for i,x in enumerate(E):
            if x in gates:continue
            y=blue[x]
            assert y in O
            for z in (F0[y],G0[y]):
                if z in gates: continue
                if z<2*k:assert y==O[-1]
                else:assert (idx[z]-i)%L in (1,2)
        # Entering on the left requires reaching the last O, within the same block.
        active={E[0]}
        for j in range(T):
            assert all(blue[x]!=O[-1] for x in active)
            active={z for x in active for z in (F0[blue[x]],G0[blue[x]]) if z not in gates}
    # Cross-check the entire short budget by enumerating what remains after the exclusions.
    core=set(range(2*k))-set(Z.values())
    physical=[(a,b,c) for c,C in enumerate((D,F,G)) for a,b in C if a in core and b in core]
    emap={frozenset(e):i for i,e in enumerate(F[:m])}
    got={}
    projected=set()
    for indices in enumerate_core(core,physical):
        colors=Counter(physical[i][2] for i in indices)
        reds=colors[1]+colors[2]
        if reds>T:continue
        J=tuple(sorted(emap[frozenset(physical[i][:2])] for i in indices if physical[i][2]==1))
        assert J not in got
        got[J]=(colors[1],colors[2])
        if reds>=(2*q+2)*N:
            for c in range(3):
                key=(c,tuple(sorted(i for i in indices if physical[i][2]==c)))
                assert key not in projected;projected.add(key)
    expect={}
    for mask in range(1<<m):
        J=tuple(i for i in range(m) if mask>>i&1)
        cover={x for i in J for x in edges[i][:2]}
        if len(cover)!=2*len(J) or any((a in cover)!=(b in cover) for a,b in groups):continue
        expect[J]=(len(J),(2*q+1)*len(J)+2*sum(edges[i][2] for i in J))
    assert expect==got
    for r in range(N+1):
        d=(2*q+2)*N+2*r
        assert 0<N<d<=T<K
        assert {J for J,z in got.items() if sum(z)==d}=={J for J in expect if len(J)==N and sum(edges[i][2] for i in J)==r}
    return K,T,len(got),sum(len(J)==N for J in got)

if __name__=='__main__':
    tests=[
        (1,True,[(0,1,0)]),
        (1,True,[(0,1,1),(0,1,0),(0,1,1)]),
        (2,True,[(0,1,0),(0,3,1),(2,1,1),(2,3,0)]),
        (2,False,[(i,j,(i+j)%2) for i,j in combinations(range(4),2)]),
        (2,False,[(0,1,0),(1,2,1),(2,0,0),(2,3,1),(2,3,0)]),
        (3,True,[(i,j,(i^j>>1)%2) for i in range(0,6,2) for j in range(1,6,2)]),
        (3,False,[(i,j,(i*j)%2) for i,j in combinations(range(3),2)]+[(i,j,1) for i,j in combinations(range(3,6),2)]+[(0,3,1)]),
    ]
    for N,bip,E in tests:
        print('2N m bip',2*N,len(E),bip,[check(E,N,bip,seed) for seed in range(3)],flush=True)

