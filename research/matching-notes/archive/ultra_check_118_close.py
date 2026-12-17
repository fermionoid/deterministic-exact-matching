"""Test the literal cyclic orders and independently search for short new alternating walks."""
from itertools import combinations
from collections import Counter, deque
import odd_permutation as op

stats=Counter()

def forests(h):
    edges=list(combinations(range(h),2))
    for s in range(h):
        for F in combinations(edges,s):
            deg=[0]*h
            comp=list(range(h))
            for u,v in F:
                deg[u]+=1
                deg[v]+=1
                x,y=comp[u],comp[v]
                if x==y or max(deg)>2:
                    break
                comp=[x if c==y else c for c in comp]
            else:
                yield F

def edges(order):
    return {tuple(sorted((x,y))) for x,y in zip(order,order[1:]+order[:1])}

def core_matching(F,S):
    if not S:
        return [frozenset()]
    a=min(S)
    out=[]
    for u,v in F:
        if u==a and v in S:
            out.extend(T|{(u,v)} for T in core_matching(F,S-{a,v}))
    return out

def shortest_new_walk(h,U,V,limit):
    # Bidirectional through undirected edges, but force color alternation by states.
    # Test each possible old->new transition; on the new-only graph,
    # choose back edges in a total order and test each by unrestricted BFS.
    D=len(U)
    adj=[[] for i in range(2*D)]
    todo=[]
    for c,order in enumerate((U,V)):
        for i,v in enumerate(order):
            for u in (order[i-1],order[(i+1)%D]):
                x,y=2*v+c,2*u+1-c
                adj[x].append(y)
                if v<h<=u:
                    todo.append((x,y))
                elif v>=h and u>=h:
                    # Any order works: a directed cycle cannot be strictly increasing.
                    # Opposite state directions use opposite orders of the new labels.
                    def rank(a):
                        b,k=divmod(a,2)
                        idx,typ=divmod(b-h,2)
                        r=2*idx+typ
                        return r if typ==k else -r
                    if rank(x)>=rank(y):
                        todo.append((x,y))
    best=limit+1
    for x,y in todo:
        dist={y:0}
        q=deque([y])
        while q:
            z=q.popleft()
            if z==x:
                best=min(best,dist[x]+1)
                break
            if dist[z]+2>=best:
                continue
            for w in adj[z]:
                if w not in dist:
                    dist[w]=dist[z]+1
                    q.append(w)
    stats['tested BFS starts']+=len(todo)
    return best if best<=limit else None

def check(h,A,B,t,requested=False):
    U,V=op.close_forests(h,A,B,t)
    D=len(U)
    d=4*(t+2)
    m=(2*h-len(A)-len(B))*d
    assert D==h+2*m and sorted(U)==sorted(V)==list(range(D))
    EU,EV=edges(U),edges(V)
    assert EU&EV==set(A)&set(B)
    for C,F in ((EU,A),(EV,B)):
        assert {e for e in C if e[1]<h}==set(F)
    shortest=2+2*((d+1)//3)
    stats['calls']+=1
    stats['even']+=int(h%2==0)
    stats['overlap']+=int(bool(EU&EV))
    result=shortest_new_walk(h,U,V,shortest if requested else shortest-1)
    if requested:
        assert h==1 and result==shortest
        # Explicit alternating simple cycle attaining the threshold, including the old label.
        def E(i): return 1+2*(i%m)
        def O(i): return E(i)+1
        walk=[E(0),0,E(d+1)]
        i=d+1
        while i<m:
            inc=min(3,m-i)
            walk.extend([O(i+int(inc==3)),E(i+inc)])
            i+=inc
        assert len(walk)==shortest+1 and walk[0]==walk[-1] and len(set(walk))==shortest
        for j,(a,b) in enumerate(zip(walk,walk[1:])):
            assert tuple(sorted((a,b))) in (EU,EV)[j%2]
        for order in (U,V):
            assert op.within(order,set(walk)) is not None
        stats['sharp']+=1
    else:
        assert result is None,(h,A,B,t,result)
    if h<=4:
        for size in range(min(t,h)+1):
            for T in combinations(range(h),size):
                S=set(T)
                for order,F in ((U,A),(V,B)):
                    H=core_matching(F,S)
                    W=op.within(order,S)
                    assert len(H)<=1
                    assert (W is None)==(not H)
                    if H:
                        assert set(W)==H[0]
                    stats['old subsets per side']+=1

def run():
    for h in range(1,5):
        fs=list(forests(h))
        for A in fs:
            for B in fs:
                for t in [0,1,4]:
                    check(h,A,B,t)
    for t in range(33):
        check(1,(),(),t,True)
    for n,E,r in [(2,[(0,1,0)],0),(2,[(0,1,1),(1,0,0)],1),
                  (4,[(0,1,1),(2,3,1),(0,3,0),(1,2,0)],2),
                  (6,[(i,(i+1)%6,i%2) for i in range(6)],1)]:
        C=op.build(n,E,r)
        check(C.h,C.A,C.B,C.t)
    print(dict(stats))
    print('even h, D',len(op.close_forests(2,(),(),0)[0]))
    print('all labels omitted on an even circle',op.within(tuple(range(4)),set(range(4))))

if __name__=='__main__':
    run()

