"""Section 56. Exact matching in a bounded neighborhood of a reference PM.

bounded() works with any PM, with a radius restriction. with_core() combines
it with the even-clique theorem and a local independence bound.
"""
from itertools import combinations

from even_dense import red_count
from even_small import _prime, _append, _independent


def bounded(n,edges,base,r,radius):
    """Find a PM of weight r dropping at most radius of the base edges."""
    E,A = tuple(edges),tuple(base)
    if n<0 or any(not (0<=u<n and 0<=v<n and w in (0,1)) for u,v,w in E):
        raise ValueError("bad colored graph")
    if any(e<0 or e>=len(E) for e in A) or sorted(
            u for e in A for u in E[e][:2])!=list(range(n)):
        raise ValueError("not a perfect matching")
    goal = r-sum(E[e][2] for e in A)
    R = min(radius,len(A))
    if abs(goal)>R or not 0<=r<=len(A):
        return None
    if goal==0:
        return A
    p = _prime(len(A))
    vectors = [tuple(pow(i+1,j,p) for j in range(R)) for i in range(len(A))]
    mate,idx = {},{}
    for i,e in enumerate(A):
        u,v,w = E[e]
        mate[u],mate[v] = v,u
        idx[u] = idx[v] = i
    starts = []
    moves = [[] for _ in range(n)]
    fixed = set(A)
    for e,(u,v,w) in enumerate(E):
        if e not in fixed and u!=v:
            for x,y in ((u,v),(v,u)):
                move = (x,mate[y],e,w-E[A[idx[x]]][2])
                starts.append(move)
                moves[x].append(move)
    # One exterior column is charged at the departing base pair per step.
    families = {(None,0):[(frozenset(),(),{0:1})]}
    for j in range(1,R+1):
        bases,nxt = {},{}
        for (path,value),family in families.items():
            for x,z,e,change in (starts if path is None else moves[path[1]]):
                root = x if path is None else path[0]
                amount = value+change
                if abs(goal-amount)>R-j:
                    continue
                new_path = None if z==root else (root,z)
                if j==R and new_path is not None:
                    continue
                state = new_path,amount
                basis = bases.setdefault(state,{})
                i = idx[x]
                for used,chosen,V in family:
                    if i in used:
                        continue
                    consumed = used|{i}
                    if new_path is None and amount==goal:
                        result = chosen+(e,)+tuple(a for l,a in enumerate(A) if l not in consumed)
                        assert sorted(v for f in result for v in E[f][:2])==list(range(n))
                        assert sum(E[f][2] for f in result)==r
                        return tuple(sorted(result))
                    if new_path is not None and idx[z] in consumed:
                        continue
                    W = _append(V,vectors[i],p)
                    if _independent(basis,W,p):
                        nxt.setdefault(state,[]).append((consumed,chosen+(e,),W))
        if not nxt:
            return None
        families = nxt
    return None


def _check_alpha(n,E,w,a):
    adj = [set() for _ in range(n)]
    for u,v,c in E:
        if u!=v and c==w:
            adj[u].add(v)
            adj[v].add(u)
    seen = set()
    for u in range(n):
        if u in seen:
            continue
        seen.add(u)
        block = [u]
        for x in block:
            for y in sorted(adj[x]-seen):
                block.append(y)
                seen.add(y)
        if a>=len(block):
            continue
        for T in combinations(block,a+1):
            if all(y not in adj[x] for x,y in combinations(T,2)):
                raise ValueError("local independence bound exceeded")


def with_core(n,edges,r,core,alpha):
    """core lists a spanning subgraph satisfying Section 52, by edge ID.

    The local independence bound of the majority color is checked whenever
    the solver needs it. A certificate violation is never used as a NO.
    """
    E,B = tuple(edges),tuple(core)
    if (n<0 or alpha<1 or any(e<0 or e>=len(E) for e in B) or
        any(not (0<=u<n and 0<=v<n and w in (0,1)) for u,v,w in E)):
        raise ValueError("bad input")
    H = tuple(E[e] for e in B)
    answer = red_count(n,H,r)
    if answer is not None:
        return tuple(B[e] for e in answer)
    if not 0<=r<=n//2:
        return None
    k = min(r,n//2-r)
    w = int(r>n//2-r)
    _check_alpha(n,E,w,alpha)
    base = tuple(B[e] for e in red_count(n,H,w*(n//2)))
    return bounded(n,E,base,r,3*alpha*k)
