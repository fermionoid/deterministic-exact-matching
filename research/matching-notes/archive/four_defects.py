"""Equal size exchanges for a matching with paired vertices.

An operation toggles one or two indexed alternating paths (or one circuit).
It can toggle a path backwards. No graph library needed.
"""
from collections import deque
from itertools import accumulate, combinations
from random import Random


def heights(a,g):
    return list(accumulate((g[i] for i in a),initial=0))


def synchronized(a,b,g):
    """Two prefixes with opposite heights. Handles zero entries directly."""
    u=heights(a,g)
    v=[-x for x in heights(b,g)]
    h=u[-1]
    assert h==v[-1] and h>0 and min(u+v)==0 and max(u+v)==h
    start=(0,0)
    end=(len(a),len(b))
    parent={start:None}
    q=deque([start])
    while end not in parent:
        i,j=q.popleft()
        for r in range(max(0,i-1),min(i+2,len(u))):
            for s in range(max(0,j-1),min(j+2,len(v))):
                # Two zeroes may be crossed separately.
                if r!=i and s!=j and u[r]==u[i]:continue
                if u[r]==v[s] and (r,s) not in parent:
                    parent[r,s]=(i,j)
                    q.append((r,s))
    moves=[]
    while end!=start:
        i,j=parent[end]
        r,s=end
        move=[]
        if i!=r:move.append(a[min(i,r)])
        if j!=s:move.append(b[min(j,s)])
        moves.append(tuple(move))
        end=(i,j)
    yield from reversed(moves)


def rotate(v,i):
    return v[i:]+v[:i]


def sweep(v,g):
    if not v:return
    y=heights(v,g)
    assert not y[-1]
    v=rotate(v,y.index(min(y)))
    y=heights(v,g)
    t=y.index(max(y))
    if not t:
        for i in v:yield (i,)
    else:
        yield from synchronized(v[:t],v[t:][::-1],g)


def schedule(path,cycles,g):
    """Disjoint lists of indices with gains in {-1,0,1}, total zero."""
    path=list(path)
    cycles=[list(c) for c in cycles]
    gain=list(g)
    while path:
        y=heights(path,gain)
        if not y[-1]:
            yield from sweep(path,gain)
            break
        if y[-1]<0:
            gain=[-v for v in gain]
            y=[-v for v in y]
        h=y[-1]
        r=y.index(h)
        l=max(i for i in range(r) if not y[i])
        yield from sweep(path[:l],gain)
        yield from sweep(path[r:][::-1],gain)
        b=[]
        left=[]
        cur=0
        path2=[]
        for c in cycles:
            vals=heights(c,gain)
            if cur==h or vals[-1]>=0:
                left.append(c)
                continue
            c=rotate(c,vals.index(max(vals)))
            for j,i in enumerate(c):
                cur-=gain[i]
                b.append(i)
                if cur==h:
                    path2=c[j+1:]
                    break
        assert cur==h
        yield from synchronized(path[l:r],b,gain)
        path=path2
        cycles=left
    yield from sweep([i for c in cycles for i in c],gain)


def covered(M):
    return {v for e in M for v in e}


def odd(U,pairs):
    return sum((i in U)!=(j in U) for i,j in pairs)


def switches(E):
    """Decompose a maximum-degree-two simple graph into trails."""
    adj={}
    for i,(a,b) in enumerate(E):
        adj.setdefault(a,[]).append(i)
        adj.setdefault(b,[]).append(i)
    done=set()
    for v in sorted(adj,key=lambda v:len(adj[v])):
        if all(e in done for e in adj[v]):continue
        a=v
        J=[]
        while True:
            e=next((i for i in adj[a] if i not in done),None)
            if e is None:break
            done.add(e)
            J.append(e)
            x,y=E[e]
            a=y if a==x else x
        yield v,a,J


def route(pairs,X,Y):
    """Edges are distinct unordered pairs normalized with smaller index first."""
    X=set(X)
    Y=set(Y)
    assert len(X)==len(Y)
    V={a:i for i,p in enumerate(pairs) for a in p}
    assert len(V)==2*len(pairs)
    W=covered(X)
    assert len(W)==len(covered(Y))==2*len(X)
    assert odd(W,pairs)<=2 and not odd(covered(Y),pairs)
    E=sorted(X^Y)
    units=[]
    gains=[]
    graph=[]
    for a,b,J in switches(E):
        H=frozenset(E[i] for i in J)
        if a==b:
            yield H
        else:
            units.append(H)
            gains.append(len(H&Y)-len(H&X))
            graph.append((V[a],V[b]))
    path=[]
    cycles=[]
    for a,b,J in switches(graph):
        if a==b:cycles.append(J)
        else:
            assert not path
            path=J
    for move in schedule(path,cycles,gains):
        yield frozenset(e for i in move for e in units[i])


def neighbors(U,n,L=4):
    """Red path. U is a set of covered positions."""
    def works(V):
        odd_run=False
        for i in range(n):
            if i in V:odd_run=not odd_run
            elif odd_run:return False
        return not odd_run
    for k in range(1,L//2+1):
        for off in combinations(sorted(U),k):
            for on in combinations([i for i in range(n) if i not in U],k):
                V=U.difference(off).union(on)
                if works(V):yield V


def seed(pairs,d):
    n=2*len(pairs)
    partner={a:b for i,j in pairs for a,b in ((i,j),(j,i))}
    U=set()
    for i in range(n):
        if i in U:continue
        j=i
        while j not in U:
            if len(U)==2*d:return frozenset(U)
            U.update([j,j^1])
            j=partner[j^1]
    assert len(U)==2*d
    return frozenset(U)


def search(pairs,d):
    """Exact exploration on the red path. Worst-case exponential."""
    r=seed(pairs,d)
    seen={r}
    q=deque([r])
    while q:
        u=q.popleft()
        if not odd(u,pairs):return u,len(seen)
        for v in neighbors(u,len(pairs)*2):
            if v not in seen and odd(v,pairs)<=4:
                q.append(v)
                seen.add(v)
    return None,len(seen)


def word(signs):
    """Realization of a balanced circular word as two all-even solutions."""
    assert signs and signs.count('+')==signs.count('-')
    seq=[]
    for a,b in zip(signs[-1:]+signs[:-1],signs):
        if a!=b:seq.append(a+b)
        seq.append(b+b)
    X=set()
    Y=set()
    endpoints=[]
    middle=[]
    gaps=[]
    i=0
    for a,b in seq:
        j=i+1+(a!=b)
        endpoints.append((i,j))
        if a==b:
            (Y if a=='+' else X).add((i,j))
        else:
            middle.append(i+1)
            (Y if a=='+' else X).add((i,i+1))
            (Y if b=='+' else X).add((i+1,j))
        gaps.append((j+1,j+2))
        i=j+3
    pairs=[(u[1],v[0]) for u,v in zip(endpoints,endpoints[1:]+endpoints[:1])]
    pairs+=list(zip(middle[::2],middle[1::2]))
    pairs+=[(u[0],v[1]) for u,v in zip(gaps,gaps[1:]+gaps[:1])]
    assert len(pairs)*2==i
    return pairs,X,Y
