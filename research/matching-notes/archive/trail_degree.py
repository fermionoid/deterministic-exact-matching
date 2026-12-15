"""Uniform candidates for low-degree Boolean predicates on T-joins.

No third-party dependencies. Edge sets are integers with bit e for edge e.
Vertex set is range(n). T has no repeated terminals. Edge triples are (u,v,c).
"""
from heapq import heappop, heappush
from itertools import product,combinations,combinations_with_replacement

def count(x):
    return bin(x).count("1")

def metric(n,E):
    G=[[] for _ in range(n)]
    for e,(u,v,c) in enumerate(E):
        if not 0<=u<n or not 0<=v<n or c<0:
            raise ValueError("expect valid endpoints and nonnegative lengths")
        d=(c<<len(E))+(1<<e)
        G[u].append((v,d,e))
        G[v].append((u,d,e))
    paths=[]
    for s in range(n):
        dist=[None]*n
        P=[None]*n
        dist[s]=0
        Q=[(0,s,0)]
        while Q:
            w,u,p=heappop(Q)
            if dist[u]!=w:continue
            P[u]=p
            for v,a,e in G[u]:
                if dist[v] is None or dist[v]>w+a:
                    dist[v]=w+a
                    heappush(Q,(w+a,v,p^(1<<e)))
        paths.append(P)
    return paths

def pairs(T):
    stack=[(T,1,())]
    while stack:
        left,j,p=stack.pop()
        if not left:
            yield p
        elif j<len(left):
            stack.append((left,j+1,p))
            stack.append((left[1:j]+left[j+1:],1,p+((left[0],left[j]),)))

def candidates(n,E,T,d,one_closed=False):
    """one_closed is only complete given a separate one-tour theorem.

    General Boolean polynomials or residues can need multiple components.
    """
    T=tuple(sorted(T))
    if d<0 or len(set(T))!=len(T) or any(v<0 or v>=n for v in T):
        raise ValueError("invalid terminal list or degree")
    if one_closed and T:
        raise ValueError("one_closed needs empty boundary")
    if len(T)%2:
        return
    d=min(d,len(E))
    P=metric(n,E)
    oriented=[(a,b,1<<e) for e,(i,j,c) in enumerate(E)
              for a,b in ([(i,j)] if i==j else [(i,j),(j,i)])]
    def walk(u,end,k,used):
        for marks in product(oriented,repeat=k):
            v=u
            x=used
            for a,b,bit in marks:
                p=P[v][a]
                if p is None:break
                v=b
                x^=p^bit
            else:
                p=P[v][end]
                if p is not None:yield x^p

    def combine(todo,left,row):
        def extend(at,budget,x):
            u,v=todo[at]
            least=int(u==v)
            max_here=budget-sum(a==b for a,b in todo[at+1:])
            for k in range(least,max_here+1):
                for f in walk(u,v,k,x):
                    yield at+1,budget-k,f
        stack=[iter([(0,left,row)])]
        while stack:
            item=next(stack[-1],None)
            if item is None:
                stack.pop()
                continue
            i,budget,x=item
            if i==len(todo):
                yield x
            else:
                stack.append(extend(i,budget,x))

    for A in pairs(T):
        for c in range(1+(min(d,1) if one_closed else d)):
            for roots in combinations_with_replacement(range(n),c):
                yield from combine(A+tuple((r,r) for r in roots),d,0)

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def boundary(E,x):
    s=0
    for e in bits(x):
        a,b,_=E[e]
        s^=(1<<a)^(1<<b)
    return s

def cost(E,x):
    return sum(E[e][2] for e in bits(x))

def solve(n,E,T,d,q,one_closed=False):
    """Pass one_closed=True only when a single closed trail suffices."""
    T=tuple(T)
    want=sum(1<<u for u in T)
    best=None
    for x in candidates(n,E,T,d,one_closed):
        if not q(x):continue
        val=cost(E,x),x
        if best is None or val<best:
            assert boundary(E,x)==want
            best=val
    return best

def red_min(n,edges,red):
    """Lowest odd red count in the complete expansion. Return value, mask."""
    E=[(i,j,int(i in red)+int(j in red)) for i,j in edges]
    # Each simple circuit contributes an integer number of red pairs.
    if all(c==1 for i,j,c in E):
        # Optimize for a bipartite auxiliary graph.
        best=None
        for s in candidates(n,E,(),2,True):
            b=count(s)
            if b%4==2 and (best is None or (b//2,s)<best):
                best=(b//2,s)
        if best:assert boundary(E,best[1])==0
        return best
    result=solve(n,E,(),2,lambda x:cost(E,x)%4==2,True)
    return None if not result else (result[0]//2,result[1])

def recover(n,E,X):
    """Given a blue perfect matching, recover corner components.
    G edges are (u,v,red bit); all corners of degree >=2 must have
    monochromatic internal edges. Missing corner pairs are permitted.
    """
    X=set(X)
    if not X<=set(range(len(E))) or any(E[e][2] for e in X):
        raise ValueError("expected blue matching")
    ends=sorted(u for e in X for u in E[e][:2])
    if ends!=list(range(n)):
        raise ValueError("expected perfect matching")
    adj=[[] for _ in range(n)]
    by_pair={}
    for e,(u,v,p) in enumerate(E):
        if not (0<=u<n and 0<=v<n and u!=v and p in (0,1)):
            raise ValueError("invalid colored edge")
        if e in X:continue
        adj[u].append((v,p))
        adj[v].append((u,p))
        by_pair[u,v]=by_pair[v,u]=e
    colors=[]
    ids=[-1]*n
    blocks=[]
    complete=True
    for u in range(n):
        if ids[u]>=0:continue
        ids[u]=len(colors)
        block=[u]
        palette=set()
        for v in block:
            for w,p in adj[v]:
                palette.add(p)
                if ids[w]<0:
                    ids[w]=ids[u]
                    block.append(w)
        if len(palette)>1:
            raise ValueError("corner uses two colors")
        if any((a,b) not in by_pair for a,b in combinations(block,2)):
            complete=False
        colors.append(next(iter(palette),0))
        blocks.append(block)
    order=sorted(X)
    D=[(ids[E[e][0]],ids[E[e][1]]) for e in order]
    return D,{i for i,p in enumerate(colors) if p},blocks,order,by_pair,complete

def expansion(n,E,X):
    """Output ('no',None), ('yes',(red number, edge ids)), or ('lower',bound)."""
    D,red,blocks,order,lookup,full=recover(n,E,X)
    result=red_min(len(blocks),D,red)
    if result is None:return 'no',None
    r,S=result
    M=[e for i,e in enumerate(order) if not (S>>i&1)]
    released={v for i in bits(S) for v in E[order[i]][:2]}
    for B in blocks:
        open_ends=[u for u in B if u in released]
        # For incomplete corners we try one pairing. Failure is inconclusive.
        for a,b in zip(open_ends[::2],open_ends[1::2]):
            if (a,b) not in lookup:return 'lower',r
            M.append(lookup[a,b])
    assert sorted(u for e in M for u in E[e][:2])==list(range(n))
    assert sum(E[e][2] for e in M)==r and r%2==1
    return 'yes',(r,sorted(M))
