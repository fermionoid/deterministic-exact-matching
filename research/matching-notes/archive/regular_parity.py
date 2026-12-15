"""Cost per parity with an explicit regular zero-price spanning multigraph.

Q rows are (u,v,c,p), indices start at zero, vertices range(n).
D is a list of indices into Q, with repetitions. The method solve()
checks the degree, odd cuts, costs modulo potentials and uses a certified
treewidth computed by a separator test (or supplied by
the caller). The method truncated() always returns only real witnesses,
but a small cap can miss the optimum or an entire parity.
"""
from cut_residue import small_cuts
from spine_parity import potential2, validate
from itertools import combinations
from functools import lru_cache

def certificate(n,Q,D):
    validate(n,Q,[None]*(n-1))
    if n==0 or n%2 or not D: raise ValueError("need positive even order")
    if any(type(i) is not int or not 0<=i<len(Q) for i in D):
        raise ValueError("reference by edge index")
    adj=[[] for _ in range(n)]
    for r,i in enumerate(D):
        u,v=Q[i][:2]
        adj[u].append((v,r))
        adj[v].append((u,r))
    k=len(adj[0])
    if not k or any(len(x)!=k for x in adj):raise ValueError("not regular")
    for t in range(k):
        for omit in combinations(range(len(D)),t):
            seen=set()
            skip=set(omit)
            for i in range(n):
                if i in seen:continue
                queue=[i]
                seen.add(i)
                for u in queue:
                    for v,e in adj[u]:
                        if e not in skip and v not in seen:
                            queue.append(v)
                            seen.add(v)
                if not t and len(queue)!=n:raise ValueError("disconnected")
                if len(queue)%2:raise ValueError("small odd cut")
    z=potential2(n,Q,D)
    if z is None:raise ValueError("no feasible price potential")
    return k,z

def greedy_width(n,Q,D):
    adj={v:set() for v in range(n)}
    for i in D:
        u,v=Q[i][:2]
        adj[u].add(v)
        adj[v].add(u)
    w=0
    while adj:
        v=min(adj,key=lambda v:(len(adj[v]),v))
        U=adj.pop(v)
        w=max(w,len(U))
        for a,b in combinations(U,2):
            adj[a].add(b)
            adj[b].add(a)
        for a in U:adj[a].discard(v)
    return w

def cap_for(k,w):
    if type(k) is not int or type(w) is not int or k<1 or w<0:
        raise ValueError("bad degree or width")
    L=30*(k+1)*(37*k+1)*(w+2)
    return 4*k*(k+1)*(3*L+3)

def _keep(row,parity,cost,edges):
    if parity not in row or row[parity][0]>cost:row[parity]=(cost,edges)

def _full(n,Q):
    # Enumerating every subset with a fixed pivot is enough when cap>=|D|.
    inc=[[] for _ in range(n)]
    for e,(u,v,w,p) in enumerate(Q):
        inc[u].append((v,w,p,e))
        inc[v].append((u,w,p,e))
    @lru_cache(None)
    def table(U):
        if not U:return {0:(0,())}
        i=(U&-U).bit_length()-1
        row={}
        for j,w,p,e in inc[i]:
            if U>>j&1:
                for q,(v,A) in table(U^(1<<i)^(1<<j)).items():
                    _keep(row,q^p,w+v,A+(e,))
        return row
    ans=table((1<<n)-1)
    table.cache_clear()
    return ans

def truncated(n,Q,D,cap):
    if cap<0:raise ValueError("negative cap")
    if cap>=len(D):return _full(n,Q)
    if n==0:return {0:(0,())}
    size=lambda mask:bin(mask).count("1")
    if n <= cap*max(1,len(D).bit_length()):
        ends=[(1<<Q[i][0])|(1<<Q[i][1]) for i in D]
        cuts=(U for U in range(1,1<<n) if size(U)%2==0
              and sum(size(a&U)==1 for a in ends)<=cap)
    else:
        cuts=small_cuts(n,[Q[i][:2] for i in D],cap)
    states={U:{} for U in cuts if U and size(U)%2==0}
    for e,(i,j,w,p) in enumerate(Q):
        U=(1<<i)|(1<<j)
        if U in states:_keep(states[U],p,w,(e,))
    by_size=sorted(states,key=lambda u:(size(u),u))
    for U in by_size:
        if size(U)==2:continue
        for A in by_size:
            if 2*size(A)>size(U):break
            if A&~U or not states[A]:continue
            for p,(v,X) in states[A].items():
                for q,(w,Y) in states.get(U^A,{}).items():
                    _keep(states[U],p^q,v+w,X+Y)
    return states.get((1<<n)-1,{})

def solve(n,Q,D,promised_width=None):
    if n==0:
        if Q or D:raise ValueError("empty vertex set")
        return {0:(0,())}
    k,_=certificate(n,Q,D)
    w=exact_width(n,Q,D) if promised_width is None else promised_width
    return truncated(n,Q,D,cap_for(k,w))


def exact_width(n,Q,D):
    """Width test by a boundary plus a connected component, O(n^(w+O(1)))."""
    A=[0]*n
    for i in D:
        u,v=Q[i][:2]
        A[u]|=1<<v
        A[v]|=1<<u
    def vertices(U):
        while U:
            t=U&-U
            yield t.bit_length()-1
            U^=t
    def parts(U):
        while U:
            C=U&-U
            frontier=C
            U^=C
            while frontier:
                t=frontier&-frontier
                frontier^=t
                added=U&A[t.bit_length()-1]
                U^=added
                frontier|=added
                C|=added
            yield C
    for w in range(greedy_width(n,Q,D)):
        @lru_cache(None)
        def feasible(C):
            S=0
            for v in vertices(C):S|=A[v]
            if bin(S&~C).count("1")>w:return False
            for v in vertices(C):
                if all(feasible(J) for J in parts(C^(1<<v))):return True
            return False
        ok=all(feasible(C) for C in parts((1<<n)-1))
        feasible.cache_clear()
        if ok:return w
    return greedy_width(n,Q,D)

