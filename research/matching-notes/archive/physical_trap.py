"""Compact construction of the path words in physical_trap.md.

An interval of blank space in the compressed layout denotes an independent
2D-point guard. Never materializes the polynomial but large padded word.
"""
from collections import Counter


def menu(a,b):
    M=b**a-1
    C=4*a+4
    W=C*(M-1)
    A={b**i-j for i in range(a) for j in [0,M]}
    weights={v:W+v*C for v in A|{0}}
    assert len(weights)==2*a+1 and min(weights.values())==0
    assert weights[1-M]==0
    return M,C,W,weights


def split(a,b,v,data=None):
    M,C,W,w=menu(a,b) if data is None else data
    assert v in w and v!=0
    h=v+(M if v<0 else 0)
    e=h//b if h!=1 else b**(a-1)
    t=(v<0)+(h==1)
    result=[e-M]*t+[e]*(b-t)
    assert all(v in w and v!=0 for v in result)
    assert sum(result)==v and len(result)==b
    assert sum(w[z] for z in result)==(b-1)*W+w[v]
    return result


def core(a,b):
    M,C,W,weights=menu(a,b)
    if 2*a+max(weights.values())>50000:
        raise ValueError('use arithmetic size instead of expanding the core')
    cuts={}
    for l,v in enumerate(sorted(weights,key=weights.get)[1:],2):
        cuts[v]=(l,l+weights[v]-2)
    n=max(r for l,r in cuts.values())+1
    for j,v in enumerate(cuts):
        cuts[v]+= (n+j+1,)
    labels=n+len(cuts)
    assert max(l for l,r,t in cuts.values())<2*a+2
    assert min(r for l,r,t in cuts.values())>2*a+3
    def L(i):return 2*i-2
    def R(i):return 2*i-1
    # Left and right endpoints are even and odd in zero-based indexing.
    arcs=[(R(i),L(i+1)) for i in range(1,n)]
    for l,r,t in cuts.values():
        arcs.extend([(R(r),L(t)),(R(t),L(l))])
    neighbors=[[] for i in range(2*labels)]
    for x,y in arcs:
        neighbors[x].append(y)
        neighbors[y].append(x)
    gate=(R(2*a+2),L(2*a+3))
    chunks=[(L(1),),gate,(R(n),)]
    seen={v for t in chunks for v in t}
    triples=[[],[]]
    for i,H in enumerate(neighbors):
        if len(H)==2:
            assert not seen.intersection([H[0],i,H[1]])
            triples[H[0]%2].append((H[0],i,H[1]))
            seen.update((H[0],i,H[1]))
    for x,y in arcs:
        if x not in seen:
            assert y not in seen
            chunks.append((y,x))
            seen.update((x,y))
    assert len(triples[0])==len(triples[1])==2*a
    for x,y in zip(*triples):chunks.extend((x,y))
    flat=[i for chunk in chunks for i in chunk]
    assert sorted(flat)==list(range(2*labels))
    assert all((i-x)%2==0 for i,x in enumerate(flat))
    lookup={x:i for i,x in enumerate(flat)}
    marked=lookup[L(cuts[0][2])]
    red={tuple(sorted((x,y))) for J in chunks for x,y in zip(J,J[1:])}
    assert red=={tuple(sorted(e)) for e in arcs}
    assert not any((v^1) in neighbors[v] for v in range(2*labels))
    start=0
    # Compressed separation of consecutive chunks by guards.
    sep=set()
    for part in chunks[:-1]:
        start+=len(part)
        sep.add(start)
    used=set()
    cycles=[]
    for i in range(2*labels):
        if i in used:continue
        v=i
        h=g=0
        while v not in used:
            u=v^1
            g+=max(v,u) in sep
            h+=1
            used.update((u,v))
            v=lookup[flat[u]^1]
        assert v==i and g>=1
        cycles.append((h,g))
    for z,(l,r,t) in cuts.items():
        assert (t==cuts[0][2])==(z==0)
        assert l<=2*a+2<r and r-l+2==weights[z]
        assert L(l) in neighbors[R(t)] and L(t) in neighbors[R(r)]
    return labels,marked,len(chunks),cycles


def specimen(p,k,c,s,a,b,build=False):
    M,C,W,w=menu(a,b)
    eta=2*k+s
    h=a*(b-1)-1
    T=(p+1)*(b-1)+eta-1
    d=h*W
    D=2*d+3
    assert k>=4 and c>=4 and min(p,s)>=0
    assert min(a,b)>=2 and h+1>=(p+1)*b+2*eta+c
    assert 1<=T and T+c<h
    for x in range(T+1,T+c+1):
        assert x-eta>=(p+1)*(b-1)
        assert h-x-eta>=p+1
    for v in w:
        if v:split(a,b,v,(M,C,W,w))
    if build:
        n0=2*a+max(w.values())
        u,z=n0+2*a,n0+1
        if n0<=50000:
            u0,j,z0,Q=core(a,b)
            assert (u0,z0)==(u,z)
            assert min(h0+g*D for h0,g in Q)>d
            return d,2*u*h+2*D*(h*z-1),len(Q),j
        return d,2*u*h+2*D*(h*z-1),'arithmetic only'
    return d,T,h


def direct_guard(D):
    # Use the two boundary vertices and fill the guard by the red phase
    # that crosses both boundaries. Its superposition with blue is one path.
    assert D%2
    color={}
    for i in range(D):
        x=2*i
        y=(2*((i+1)%D))+1
        color[x]=y
        color[y]=x
    v=-1
    seen=set()
    for _ in range(D):
        x=v+1
        assert x not in seen
        v=color[x]
        seen.update((x,v))
    assert v==2*D-1 and len(seen)==2*D


def verify():
    log=Counter()
    for D in range(3,201,2):
        direct_guard(D)
        log['guards']+=1
    for p in range(9):
        for k in range(4,23):
            for c in (4,5,8,15):
                s=k-4
                for a,b in [(p+2,p+2+7*max(k,c)),(2*(p+1)+2*(2*k+s)+c,2)]:
                    specimen(p,k,c,s,a,b)
                    log['parameters']+=1
    for a in (2,3,4):
        for b in range(2,8):
            h=a*(b-1)-1
            M,C,W,w=menu(a,b)
            if 2*a+max(w.values())<=50000:
                core(a,b)
                log['cores']+=1
            S={0}
            for _ in range(h):
                S={(i+b**j)%M for i in S for j in range(a)}
                assert 0 not in S
            log['zero tests']+=1
    for p,b in [(0,22),(1,23),(2,24)]:
        print(p,b,specimen(p,4,4,0,p+2,b,True))
    print(log)


if __name__=='__main__':verify()
