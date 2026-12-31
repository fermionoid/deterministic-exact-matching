"""Check the compressed spatial wires coefficient by coefficient, for all four
anchor basis vectors at once. Laurent coefficients are 4 by 4, scaled by four.
"""
from collections import defaultdict, Counter, deque
from random import Random
from ultra_check_259_verify import parse, dot

J=range(4)
I=tuple(4*int(i==j) for i in J for j in J)
O=(0,)*16

def add(A,B):return tuple(a+b for a,b in zip(A,B))
def sub(A,B):return tuple(a-b for a,b in zip(A,B))
def mul(A,B):
    C=tuple(sum(A[4*i+k]*B[4*k+j] for k in J) for i in J for j in J)
    assert all(x%4==0 for x in C)
    return tuple(x//4 for x in C)

def shift(X,j):return {k+j:v for k,v in X.items()}

def switch(P,X,Y):
    A={};B={}
    for k in X.keys()|Y.keys():
        x=X.get(k,O);y=Y.get(k,O)
        t=mul(P,sub(y,x))
        p,q=add(x,t),sub(y,t)
        if p!=O:A[k]=p
        if q!=O:B[k]=q
    return A,B

def input_data(g):
    raw={(x,y):(j,tuple(4*a*b//dot(v,v) for a in v for b in v))
         for (x,y,j),v in parse().items()}
    if g==1:
        return 6,3,[(x,y,int(j<3),{j:P}) for (x,y),(j,P) in raw.items()]
    edges=[];n=6
    # Allocate the auxiliary blue slots after the first 6g slots.
    r=4*g-1
    def index(j):return j if j<3*g else j+g-1
    for x in range(6):
        group=[(y,j,P) for (a,y),(j,P) in raw.items() if a==x]
        for t,(y,j,P) in enumerate(group):
            prev=x
            for i in range(g):
                z=n if i<g-1 else y
                edges.append((prev,z,int(j<3),{index(j*g+i):P}))
                if z!=y:
                    E={index(6*g+3*(x*(g-1)+i)+s-1):group[(t+s)%4][2] for s in (1,2,3)}
                    edges.append((n,z,0,E))
                    prev=n
                    n+=1
    extra=6*g+18*(g-1)+g-1
    for i in range(2*g-2):
        red=i<g-1
        if not red:
            a=extra
            extra+=1
        else:a=3*g+i
        edges.extend([(n,n,1,{a:I} if red else {}),(n,n+1,0,{} if red else {a:I}),
                      (n+1,n,0,{} if red else {extra:I}),(n+1,n+1,0,{extra:I} if red else {})])
        extra+=1
        n+=2
    assert extra==n==28*g-22
    return n,r,edges

def circuit(g,seed):
    rng=Random(seed)
    n,r,edges=input_data(g)
    incidence=[defaultdict(lambda:O) for _ in range(3)]
    L=defaultdict(lambda:O); R=defaultdict(lambda:O)
    enlarged=[]
    for x,y,red,p in edges:
        E=O
        for j,U in p.items():
            assert (j<r)==bool(red)
            assert mul(U,U)==U
            for h,i in enumerate((x,y,j)):incidence[h][i]=add(incidence[h][i],U)
            L[x,j]=add(L[x,j],U)
            R[y,j]=add(R[y,j],U)
            E=add(E,U)
        enlarged.append((n+x,n+y,red,E))
    assert all(len(d)==n and set(d.values())=={I} for d in incidence)
    enlarged.extend((j,x,0,P) for (x,j),P in L.items())
    enlarged.extend((2*n+y,2*n+j,0,P) for (y,j),P in R.items())
    m=len(enlarged)
    a=m+1;T=(3*n-1)*a+r;b=(3*n+1)*a
    # One channel per input port. Side 0 input-time positions are columns.
    groups={(side,x):[] for side in range(2) for x in range(3*n)}
    proj={}
    for j,(x,y,c,P) in enumerate(enlarged):
        assert mul(P,P)==P
        for side,v in enumerate((x,y)):
            port=2*j+side
            groups[side,v].append(port)
            proj[port]=P
    sw=[];neg=[[],[]]
    for (side,x),ports in groups.items():
        rng.shuffle(ports)
        for t in ports[1:]:
            sw.append((ports[0],t,proj[t]))
            neg[side].append(t)
    def pos(side,x):return groups[side,x][0]
    # First-stage swaps complete. Only side 0 sees second-stage switches.
    for seq in ([pos(0,x) for x in range(3*n)],neg[0][:]):
        rng.shuffle(seq)
        sw.extend((seq[0],v,O) for v in seq[1:])
    wires=[[] for _ in range(2*m)]
    columns=set()
    Zops=[]
    for j,(u,v,P) in enumerate(sw):
        assert (u-v)%2==0
        t=4*j
        wires[u].append((t,t+2));wires[v].append((t+1,t+3))
        if u%2==0:
            Zops.append(((t+2,t+3),(t,t+1),P))
        else:Zops.append(((t,t+1),(t+2,t+3),P))
    count=4*len(sw)
    W=[]
    for u,p in enumerate(wires):
        if not p:
            p.append((count,count+1))
            Zops.append(((count+1-u%2,),(count+u%2,),None))
            count+=2
        for start,end in p:columns.add((start,end)[u%2])
        for (_,x),(y,_) in zip(p,p[1:]):
            W.append((x,y,0) if u%2 else (y,x,0))
    for j,(_,_,c,_) in enumerate(enlarged):W.append((wires[2*j][0][0],wires[2*j+1][0][0],c))
    # Physical Q edges go from right-side output column to left-side output row.
    def join(right,left,t):return wires[right][-1][1],wires[left][-1][1],t
    for j in range(2*n):
        W.append(join(pos(1,j),pos(0,j+n),a))
    rng.shuffle(neg[1])
    cuts=[join(v,u,b) for v,u in zip(neg[1],neg[0])]
    init={v:{} for u,v,t in cuts}
    for j in range(n):
        u,v,t=join(pos(1,2*n+j),pos(0,(j+1)%n),a if j<n-1 else -T)
        cuts.append((u,v,t))
        h=(j+1)%n
        init[v]={3*a*h+min(h,r):I}
    assert len(columns)==count//2
    assert sorted(u for u,v,t in W+cuts)==sorted(columns)
    assert sorted(v for u,v,t in W+cuts)==sorted(set(range(count))-columns)
    assert sorted(u for src,dst,P in Zops for u in dst)==sorted(columns)
    assert sorted(u for src,dst,P in Zops for u in src)==sorted(set(range(count))-columns)
    # Compute from the cut rows using local wire operations, no R*AL shortcuts.
    ops=[((u,),(v,),t) for u,v,t in W]
    for src,dst,P in Zops:
        # A fixed P=0 gives two independent direct wires, even if the
        # two wires occur in different stages of the cyclic propagation.
        if P==O:ops.extend(((u,),(v,),0) for u,v in zip(src,dst))
        else:ops.append((src,dst,P))
    dependencies=defaultdict(list)
    left=[]
    for j,(src,dst,action) in enumerate(ops):
        left.append(len(src))
        for u in src:dependencies[u].append(j)
    val=dict(init)
    q=deque(init)
    while q:
        u=q.popleft()
        for j in dependencies[u]:
            left[j]-=1
            if left[j]:continue
            src,dst,act=ops[j]
            if len(dst)==2:out=switch(act,val[src[0]],val[src[1]])
            else:out=(shift(val[src[0]],act or 0),)
            for v,z in zip(dst,out):
                assert v not in val
                val[v]=z
                q.append(v)
    assert len(val)==count
    for u,v,t in W+cuts:assert shift(val[u],t)==val[v]
    for src,dst,P in Zops:
        if P is None:assert val[src[0]]==val[dst[0]]
        else:assert switch(P,val[dst[0]],val[dst[1]])==(val[src[0]],val[src[1]])
    assert val[cuts[-1][1]]=={0:I}
    return g,n,r,m,len(sw),count,max(map(len,val.values())),max(k for p in val.values() for k in p)

if __name__=='__main__':
    print('g,n,r,m-expanded,switches,ports,max-terms,max-degree')
    for g in (1,2,3,5):
        for seed in (9,260):print(*circuit(g,seed))

