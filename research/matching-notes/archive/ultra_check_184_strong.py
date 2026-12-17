"""Round 184. Pure Python exact counterexample to all six step multisets.
Use Python 3.11, no -O, no external modules. D,F are red, G is the counted matching.
"""
from itertools import permutations,product
from collections import Counter
from hashlib import sha256

def inv(P):
    I=[None]*len(P)
    for i,v in enumerate(P):I[v]=i
    assert all(x is not None for x in I)
    return I

def parity(P):
    # Signed bitset inversion count.
    mask=0;s=1
    for j in P:
        assert not (mask>>j)&1
        if (mask>>j).bit_count()%2:s=-s
        mask|=1<<j
    return s

def small():
    return {'D':list(range(1,15))+[0],
            'F':[11,12,7,2,3,1,14,0,4,5,9,13,8,6,10],
            'G':list(range(15))}

def build():
    T=20;L=4*T+7;c=2*T+2
    # A base vertex i has a left port 2*i and a right port 2*i+1.
    red=[{},{}];blue={}
    def edge(M,u,v):
        assert (u^v)&1 and u not in M and v not in M
        M[u]=v;M[v]=u
    k=3
    for h,lengths in enumerate(((2,2,5),(3,5,3))):
        for i,d in enumerate(lengths):
            P=[i]+list(range(k,k+d-1))+[(i+1)%3];k+=d-1
            if h:P=P[::-1]
            for j,(u,v) in enumerate(zip(P,P[1:])):
                col=h^int(d==5 and j==1)
                edge(red[col],2*u,2*v+1)
    assert k==17
    for i in range(k):edge(blue,2*i,2*i+1)
    # Red components. A slot is described by entry side and missing edge colour.
    seg=[]
    for u in range(2*k):
        if all(u in M for M in red):
            seg.append((red[0][u],u,red[1][u]))
        else:
            if u%2:continue
            v=next(M[u] for M in red if u in M)
            if sum(v in M for M in red)==1:seg.append((u,v))
    assert len(seg)==14 and sorted(v for P in seg for v in P)==list(range(2*k))
    side=0;missing=0
    slots=[]
    for size in [2]*5+[3]+[2]*3+[3]*5:
        possible=[Q for P in seg if len(P)==size for Q in (P,P[::-1])
                  if Q[0]%2==side and Q[0] not in red[missing]]
        Q=min(possible);seg=[P for P in seg if P not in (Q,Q[::-1])]
        slots.append((Q,missing))
        if size%2:side^=1;missing^=1
    assert (side,missing)==(0,0) and not seg
    for j,(Q,_) in enumerate(slots):
        nxt,z=slots[(j+1)%len(slots)]
        U=[2*(k+i)+nxt[0]%2 for i in range(L)]
        W=[u^1 for u in U];k+=L
        for u,v in zip(U,W):edge(red[1-z],u,v)
        for u,v in zip([Q[-1]]+W,U+[slots[(j+1)%len(slots)][0][0]]):edge(red[z],u,v)
        for i,u in enumerate(U):
            if i!=c:edge(blue,u,W[(i+1)%L])
    assert k==1235
    def ends(M):
        A={}
        seen=set()
        for start in range(2*k):
            if start in blue or start in seen:continue
            u=start
            while True:
                assert u not in seen
                v=M[u];seen.add(u);seen.add(v)
                if v not in blue:break
                u=blue[v]
            edge(A,start,v)
        assert len(seen)==2*k
        return A
    P,Q=map(ends,red)
    while len(P)>2:
        x=min(i for i in P if not i%2)
        y=min(i for i in P if i%2 and i not in (P[x],Q[x]))
        for M in (P,Q):
            a=M.pop(x);b=M.pop(y)
            del M[a];del M[b]
            edge(M,a,b)
        edge(blue,x,y)
    x,y=P.keys();assert P==Q
    edge(blue,x,y)
    base={name:[M[2*i]//2 for i in range(k)] for name,M in zip("DFG",red+[blue])}
    list(views(base))
    # Shift one noncore edge of D by +1, one of F by +2, all others by 0.
    return {name:[3*v+(sheet+(shift if i==17 else 0))%3 for i,v in enumerate(base[name]) for sheet in range(3)]
            for name,shift in zip('DFG',(1,2,0))}

def views(E):
    n=len(E['G'])
    for a,b,c in permutations('DFG'):
        I=inv(E[a]);L=[];x=0;pos=[-1]*n
        for t in range(n):
            assert pos[x]<0
            pos[x]=t;L.append(x);x=I[E[b][x]]
        assert x==0
        ds=[(pos[I[E[c][x]]]-pos[x])%n for x in range(n)]
        assert min(ds)>=2
        yield a+b+c,ds

def allsolutions(E,t):
    # Contract G to obtain a directed graph. Short cycles can be found by
    # reverse bounded-distance searches followed by simple-cycle enumeration.
    n=len(E['G']);I=inv(E['G'])
    out=[[(I[E[k][i]],k) for k in "DF"] for i in range(n)]
    incoming=[[] for _ in out]
    for i,row in enumerate(out):
        for j,k in row:incoming[j].append(i)
    cycles=[]
    for s in range(n):
        dist={s:0};todo=[s]
        for v in todo:
            if dist[v]==t-1:continue
            for u in incoming[v]:
                if u>s and u not in dist:dist[u]=dist[v]+1;todo.append(u)
        def walk(path,letters):
            for z,label in out[path[-1]]:
                if z==s:cycles.append(tuple(zip(path,letters+[label])))
                elif z not in path and len(path)+dist.get(z,t)<=t:
                    walk(path+[z],letters+[label])
        walk([s],[])
    print('short cycles:',sorted(Counter(map(len,cycles)).items()))
    acc=[]
    def pack(start,A):
        if len(A)==t:acc.append(''.join(A.get(i,'G') for i in range(n)));return
        for j in range(start,len(cycles)):
            C=cycles[j]
            if len(A)+len(C)<=t and not any(v in A for v,k in C):
                pack(j+1,A|dict(C))
    pack(0,{})
    assert len(acc)==len(set(acc))
    return acc

def check(E,t):
    n=len(E['G']);A=list(views(E));assert len(A)==6
    print('K,b',n,n-t)
    sols=allsolutions(E,t)
    winding=Counter();detail=Counter();signs=Counter()
    for w in sols:
        M=[E[c][i] for i,c in enumerate(w)]
        s=parity(M); signs[s]+=1
        counts=tuple(w.count(c) for c in 'DFG')
        h=[];W=[]
        for abc,ds in A:
            steps=tuple(sorted(ds[i] for i,k in enumerate(w) if k==abc[2]))
            d,r=divmod(sum(steps)+w.count(abc[1]),n)
            assert r==0;W.append(d);h.append(steps)
        winding[counts,tuple(W)]+=s
        detail[counts,tuple(h)]+=s
        if n==15:print(w,'%+d'%s)
        else:assert all(k=='G' for k in w[51:])
    print('signs',signs,'winding cells',winding)
    print('histogram cells',len(detail),'signed totals',sorted(detail.values()))
    assert not any(winding.values()) and len(winding)==1
    if n==15:
        assert len(sols)==14 and len(detail)==4
    else:
        assert len(sols)==12 and len(detail)==1 and not any(detail.values())
        print('full histograms hash',sha256(str(next(iter(detail))).encode()).hexdigest())

if __name__=='__main__':
    check(small(),6)
    check(build(),20)

