"""Joint additive feasibility with witnesses. Uses networkx for linear PM.

Each edge is (u,v,tuple_of_bits). For an integer target vector and integer
tolerance g>=0, either return an actual PM within g in every coordinate, or
None certifying that no PM has the EXACT target. For fixed dimension d and
fixed positive g/n the algorithm is deterministic polynomial time. The
simpler implementation uses a full tree of pairwise midpoints.
"""
from itertools import combinations
if __package__:
    from .augment_dual import dual
    from .general_cut import choose
    from .additive_general import _extreme
else:
    from augment_dual import dual
    from general_cut import choose
    from additive_general import _extreme


def _weight(E,P,d):
    return tuple(sum(E[e][2][j] for e in P) for j in range(d))


def _midpoint(E,A,B,d):
    """Hobby-Rice rounding on the ordered pairs of differing edges."""
    old={v:e for e in A for v in E[e][:2]}
    new={v:e for e in B for v in E[e][:2]}
    joint=set(A)&set(B)
    used=set(joint)
    units=[]
    for e in sorted(A):
        if e in used:
            continue
        x=E[e][0]
        while old[x] not in used:
            f=old[x]
            used.add(f)
            u,v,_=E[f]
            y=x^u^v
            g=new[y]
            u,v,_=E[g]
            x=y^u^v
            units.append((f,g))
    m=len(units)
    order=range(1,m)
    delta=[[0]*d]
    for f,g in units:
        delta.append([v+a-b for v,a,b in zip(delta[-1],E[f][2],E[g][2])])
    # Reversing all signs gives the same absolute error.
    for k in range(min(d,m-1)+1):
        for pivots in combinations(order,k):
            z=delta[-1][:]
            for i,t in enumerate(pivots):
                sign=2 if i%2==k%2 else -2
                z=[x+sign*y for x,y in zip(z,delta[t])]
            # For k changes starting with A, the coefficient of the first
            # endpoint relative to the final block is (-1)^k * 2.
            if max(map(abs,z))>d:
                continue
            M=set(joint)
            covered={v for e in M for v in E[e][:2]}
            i=0
            for j,pair in enumerate(units):
                if i<k and j==pivots[i]:
                    i+=1
                e=pair[i%2]
                u,v,_=E[e]
                if u not in covered and v not in covered:
                    M.add(e)
                    covered.update((u,v))
            assert len(A)-len(M)<=d
            return M
    if not m:
        return joint
    raise AssertionError("Hobby-Rice pattern was missed")


def _repair(E,V,ids,M,stats):
    """One augmentation in a block, using dummy vertices for extra holes."""
    vertices=sorted(V)
    idx={v:i for i,v in enumerate(vertices)}
    free=set(V)-{v for e in M for v in E[e][:2]}
    p=len(free)//2
    assert p>0
    N=len(V)
    C=[(idx[E[e][0]],idx[E[e][1]],int(e not in M)) for e in ids]
    match={i for i,e in enumerate(ids) if e in M}
    for k,v in enumerate(sorted(free)[2:]):
        for x in vertices:
            if v==x:
                match.add(len(C))
            C.append((N+k,idx[x],int(v!=x)))
    y,z,W=dual(N+2*p-2,C,match)
    L=len(set(W)-match)
    restored={ids[e] for e in W if e<len(ids)}
    assert len(restored)==len(M)+1
    stats["repairs"]+=1
    if p>1:
        stats["dummy"]+=1
    return restored,L,(N+2*p-2,y,z,L,p,vertices)


def _split(witness):
    size,y,z,L,p,vertices=witness
    T,cap,kind=choose(size,y,z,L)
    S={v for i,v in enumerate(vertices) if i in T}
    if not S or len(S)==len(vertices):
        return {vertices[0]},1
    return S,cap+p-1


def solve(n,edges,target,g,stats=None):
    """Return a witness with componentwise error <=g, or certify exact NO."""
    E=tuple(edges)
    target=tuple(target)
    d=len(target)
    if n<0 or d<1 or type(g) is not int or g<0:
        raise ValueError("invalid size, target dimension or tolerance")
    if any(type(t) is not int for t in target):
        raise ValueError("integer targets required")
    if any(len(a)!=d or not(0<=u<n and 0<=v<n) or
           any(w not in (0,1) for w in a) for u,v,a in E):
        raise ValueError("invalid edge")
    if stats is None:
        stats={}
    stats.update(calls=0,repairs=0,dummy=0,branches=0,splits=0,mixtures=0)
    if n%2 or any(t<0 or t>n//2 for t in target):
        return None
    if not n:
        return ()
    # h averaging levels. n sqrt(d)/ (2 sqrt(K)) <= g/2.
    h=max(1,((d*n*n-1)//max(1,g*g)).bit_length())
    K=1<<h
    def close(M):
        return all(abs(a-b)<=g for a,b in zip(_weight(E,M,d),target))
    def rec(blocks,fixed):
        stats["calls"]+=1
        pieces=[]
        for V in blocks:
            if len(V)%2:
                return None
            if not V:
                continue
            idx={v:i for i,v in enumerate(sorted(V))}
            ids=[e for e,(u,v,_) in enumerate(E) if u in V and v in V and u!=v]
            pieces.append((V,idx,ids))
        if not pieces:
            return tuple(sorted(fixed)) if close(fixed) else None
        total=[0]*d
        pool=[]
        for _ in range(K):
            M=set(fixed)
            for V,idx,ids in pieces:
                F=[(idx[E[e][0]],idx[E[e][1]],
                    sum(a*b for a,b in zip(E[e][2],total))) for e in ids]
                W=_extreme(len(V),F,-1)
                if W is None:
                    return None
                M.update(ids[e] for e in W)
            if close(M):
                return tuple(sorted(M))
            diff=[a-b for a,b in zip(_weight(E,M,d),target)]
            if sum(a*b for a,b in zip(total,diff))>0:
                return None
            total=[a+b for a,b in zip(total,diff)]
            pool.append(M)
            if g==0:
                break
        failure=None
        if not g:
            V=pieces[0][0]
            S,cap={min(V)},1
        else:
            while len(pool)>1 and failure is None:
                new=[]
                for A,B in zip(pool[::2],pool[1::2]):
                    if A==B:
                        new.append(A)
                        continue
                    M=_midpoint(E,A,B,d)
                    stats["mixtures"]+=1
                    worst=None
                    for V,idx,ids in pieces:
                        Q=M.intersection(ids)
                        while 2*len(Q)<len(V):
                            R,L,witness=_repair(E,V,ids,Q,stats)
                            M.difference_update(Q)
                            M.update(R)
                            Q=R
                            if worst is None or L>worst[0]:
                                worst=(L,V,witness)
                    if close(M):
                        return tuple(sorted(M))
                    err=max(abs(2*c-a-b) for c,a,b in zip(
                            _weight(E,M,d),_weight(E,A,d),_weight(E,B,d)))
                    if err*h>g:
                        failure=worst if worst else (0,pieces[0][0],None)
                        break
                    new.append(M)
                pool=new
            if failure is None:
                assert close(pool[0])
                return tuple(sorted(pool[0]))
            _,V,witness=failure
            S,cap=_split(witness) if witness else ({min(V)},1)
        stats["splits"]+=1
        cut=[e for e,(u,v,_) in enumerate(E)
             if u in V and v in V and (u in S)!=(v in S)]
        remaining=[Q for Q in blocks if Q!=V]
        for k in range(len(S)%2,min(cap,len(S),len(V-S),len(cut))+1,2):
            for F in combinations(cut,k):
                Z={v for e in F for v in E[e][:2]}
                if len(Z)!=2*k:
                    continue
                stats["branches"]+=1
                R=rec(remaining+[S-Z,V-S-Z],fixed.union(F))
                if R is not None:
                    return R
        return None
    return rec([set(range(n))],set())
