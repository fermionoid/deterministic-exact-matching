"""Exhaustive upper bound on savings using acyclic digraphs and properly coloured cycles."""
from functools import lru_cache
from itertools import combinations
import sys
def bits(s):
    while s:
        x=s&-s;s-=x;yield x.bit_length()-1
def data(n):
    D=sorted({i*i%n for i in range(1,n)})
    assert len(D)==n//2 and all(n-d not in D for d in D)
    E=[{} for _ in range(n)]
    for i in range(n):
        for c,d in enumerate(D):E[i][(i+d)%n]=c%3
    return E
def solve(n,goal,full=True):
    G=data(n)
    S=(1<<n)-1
    O=[[sum(1<<j for j,a in Q.items() if a!=c) for c in range(4)] for Q in G]
    @lru_cache(None)
    def ub(V):
        b=0
        for i in bits(V):
            W=V^(1<<i)
            for c in (3,0,1,2):
                b=max(b,1+(c==3)+ub(W&~O[i][c]))
        return b
    A=[];C=[];nodes=0;passed=0
    def bad(i,c):
        # vertices of A are already sinks first. i has only outgoing edges into A.
        T=[(j,G[i][a]) for j,a in enumerate(A) if O[i][c]>>a&1]
        if len({x for j,x in T})<=1:return False
        for (a,x),(b,y) in combinations(T,2):
            if x!=y and (O[A[a]][C[a]]>>A[b]&1 or O[A[b]][C[b]]>>A[a]&1):return True
        if not full:return False
        # Any proper cycle through the appended source needs a compatible path
        # between two of its earlier out-neighbours of different colours.
        H=[[] for a in A]
        for a,b in combinations(range(len(A)),2):
            if O[A[b]][C[b]]>>A[a]&1:
                H[b].append((a,G[A[b]][A[a]],-1))
                H[a].append((b,-1,G[A[b]][A[a]]))
        for a,x in T:
            end={b for b,y in T if x!=y}
            def dfs(z,prev,seen):
                if z in end:return True
                return any(dfs(b,v,seen|1<<b) for b,u,v in H[z]
                         if not seen>>b&1 and (prev<0 or prev!=u))
            if dfs(a,-1,1<<a):return True
        return False
    def rec(V,q):
        nonlocal nodes,passed
        nodes+=1
        if q<=0:return list(zip(A,C))
        if 2*V.bit_count()<q or ub(V)<q:return
        passed+=1
        for i in (bits(V) if A else (0,)):
            for c in (3,0,1,2):
                W=(V^(1<<i))&~O[i][c]
                t=q-1-(c==3)
                if 2*W.bit_count()<t or ub(W)<t:continue
                # At each removal the smallest sink was chosen.
                ok=True
                for a in reversed(A):
                    if O[i][c]>>a&1:break
                    if a>i:ok=False;break
                if not ok or bad(i,c):continue
                A.append(i);C.append(c)
                z=rec(W,t)
                if z:return z
                A.pop();C.pop()
    z=rec(S,goal)
    print('n',n,'score',goal,'upper',ub(S),'nodes',nodes,passed,'solution',z,flush=True)
    return z
if __name__=='__main__':
    n=int(sys.argv[1])
    for t in map(int,sys.argv[2:]):
        if solve(n,t):break

