"""Check a high-order zero of a near-matching coordinate.

Enumerate all near matchings directly by expanding bipartite permutations.
Compare formal supports with the weighted signed sums and with arbitrary
changes confined to fewer than k variables.
"""
from random import Random
from collections import Counter,defaultdict
from hole_pencil import rank,squarefree


def trap(k):
    m=k+1
    A=[(i,j) for i in range(1,k+1) for j in "XYZ"]
    B=[(0,j) for j in range(m)]
    core=A+B
    C=[(-1,j) for j in range(k+3)]
    names=core+C
    ix={w:i for i,w in enumerate(names)}
    r=len(names)
    h=r
    E=[]
    def edge(i,j,c):
        E.append((ix[i],ix[j] if j in ix else h,c))
        return len(E)-1
    for w in names:edge(w,w,0)
    for u,v in zip(core,core[1:]+core[:1]):edge(u,v,int(u in B))
    for s in range(1,k):edge(B[0],B[m-s],0)
    for i,w in enumerate(C):
        edge(w,"h",int(i==1))
        if i:edge(w,C[i-1],int(i>1))
    for w in core:
        i,j=w
        f=k+2-j if not i else (i+2 if j=="Z" else i+1)
        edge(w,C[f],0)
        if j=="Z":edge(w,C[f-1],1)
    base=len(E)
    pin=[]
    for i in range(1,k+1):
        X,Y,Z=[(i,c) for c in "XYZ"]
        e=edge(Z,X,1)
        f=edge(Z,Y,1)
        pin.append((e,f,ix[X],len(names)+ix[X]))
    assert len({(u,v) for u,v,c in E})==len(E)
    return r,E,base,pin,ix,h


def declarations(r,E):
    """Support in rows of f and -R f, with the sign convention up to a scalar."""
    edges=[[] for _ in range(r)]
    red=[[] for _ in range(r+1)]
    for i,(u,v,c) in enumerate(E):
        edges[u].append((i,v,c))
        if c:red[v].append((i,u))
    # Process the auxiliary rows first, then follow the core cycle.
    k=(r-4)//5
    cut=4*k+1
    order=list(range(cut,r))+list(range(cut))
    remaining=[0]*(r+1)
    for i in range(r-1,-1,-1):
        remaining[i]=remaining[i+1]
        for _,v,_ in edges[order[i]]:remaining[i]|=1<<v
    full=(1<<(r+1))-1
    def go(pos,free,c,negative,chosen,blue):
        stuck=free&~remaining[pos]
        if stuck&(stuck-1):return
        if not free&(free-1):
            v=free.bit_length()-1
            yield (0,v,c),negative,chosen
            for j,u in red[v]:
                if blue>>u&1:yield (1,u,c),negative,chosen+(j,)
            return
        u=order[pos]
        for j,v,d in edges[u]:
            if not (free>>v&1):continue
            plus=bin(free&((1<<v)-1)).count("1")%2
            yield from go(pos+1,free^(1<<v),c+d,negative^plus,chosen+(j,),blue|((1-d)<<u))
    yield from go(0,full,0,0,(),0)


def coefficients(records,weights):
    table=Counter()
    for key,sgn,chosen in records:
        v=1-2*sgn
        for j in chosen:v*=weights[j]
        table[key]+=v
    return {k:v for k,v in table.items() if v}


def verify(k,seed=201239):
    r,E,base,groups,ix,h=trap(k)
    rng=Random(seed+k)
    original={key for key,sgn,p in declarations(r,E[:base])}
    x=[rng.randint(2,100001) for _ in E]
    for e,f,a,b in groups:
        t=rng.randint(1,100)
        x[e],x[f]=t*x[a],t*x[b]
    actual=set()
    records=[]
    counts=Counter()
    def stream():
        for key,sgn,p in declarations(r,E):
            counts[key[0]]+=1
            actual.add(key)
            if key not in original:records.append((key,sgn,p))
            yield key,sgn,p
    tab=coefficients(stream(),x)
    missing=actual-original
    assert missing=={(0,h,k),(0,ix[-1,0],k),(1,ix[-1,1],k)},missing
    assert set(tab)==original
    top=max(t for tag,v,t in original if tag==0)
    rows=[]
    for v in range(r+1):
        f=[tab.get((0,v,i),0) for i in range(top+1)]
        if k<=4:assert squarefree(f[:max(i for i,z in enumerate(f) if z)+1])
        rows.append(f+[0]*top)
    for u in range(r):
        rows.append([0]*(top+1)+[tab.get((1,u,i),0) for i in range(top)])
    assert rank(rows)==2*top+1
    # Each target term contains every local choice. In one untouched block
    # switching the two arcs pairs the monomials with opposite signed weight.
    assert len(records)==3*(2**k)
    for e,f,a,b in groups:
        known=defaultdict(int)
        for key,sgn,p in records:
            assert (e in p)^(f in p)
            assert (e in p)==(b in p) and (f in p)==(a in p)
            var=(e,b) if e in p else (f,a)
            known[(key,frozenset(p)-set(var))]+=(1-2*sgn)*x[var[0]]*x[var[1]]
        assert set(known.values())=={0}
    for e,f,a,b in groups:x[e]+=1
    assert set(coefficients(records,x))==missing
    print(k,2*r+1,len(E),counts[0],len(tab),len(actual),len(records),flush=True)


if __name__=="__main__":
    for k in range(2,8):verify(k)
