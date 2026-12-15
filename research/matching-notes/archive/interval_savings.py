"""DP over chord options for the one-protected-interval parity bound.

solve(n, outside, inside=None) returns None or (cost, ((side,index),...)).
A side is 1 for inside, 0 for outside. Indices refer to the original lists.
Each option: (u,v,cost,tag,resource). With inside=None resource is
0 (ordinary minimum) or 1 (an exceptional price). Total allowed is 1.
With an inside list resource is a set of F edges encoded as a bitmask,
required disjoint within the inside list selected. Outside uses resource 0
and must already avoid the inside ground set. Its options may collide.

The input supplies options, not an oracle for computing parity prices.
Witnesses here are formal chord systems. Only integer prices are used.
"""
from collections import defaultdict
from functools import lru_cache
from math import inf

def solve(n, outside, inside=None):
    if not isinstance(n,int) or n < 2 or n % 2:
        raise ValueError("even circle required")
    guarded = inside is not None
    lists = [tuple(outside)] + ([tuple(inside)] if guarded else [])
    active = set()
    for side, options in enumerate(lists):
        for u,v,w,t,b in options:
            if not (all(isinstance(k,int) for k in (u,v,t))
                    and 0 <= u < n and 0 <= v < n and u != v and t in (0,1)
                    and isinstance(w,int) and isinstance(b,int) and b >= 0):
                raise ValueError("bad option")
            if not side and b > int(not guarded):
                raise ValueError("bad outside resource")
            active.update((u,v))
    if not lists[0] or (guarded and not lists[1]):
        return None

    # Keep parity, cyclic order, and the option indices. Insert at most
    # one unused position before each active position and after the last.
    pos = {}
    end = 0
    for x in sorted(active):
        end += (x-end)%2
        pos[x] = end
        end += 1
    n = end+end%2
    edges = defaultdict(list)
    for side,options in enumerate(lists):
        for i,(x,y,w,t,b) in enumerate(options):
            u,v = pos[x],pos[y]
            edges[side,u,v].append((i,w,t,b))
            edges[side,v,u].append((i,w,t,b))

    def union(a,b):
        if a & b:
            return None
        return a | b

    def pair(a,b):
        # An adjacent pair of neighbors of one center.
        if a and b and a[1] != b[1]:
            return a[0]+b[0]
        return -inf

    def other(w,t,last):
        # The other neighbor is the parent. Save the cost of the
        # complement of the deletion. Final tag is 1 throughout.
        if last and t == last[1]:
            return w-last[0]
        return inf

    # Stack state at a center endpoint: total cost w and tag t, resource,
    # max deletion strictly below this center, minimum complementary
    # cost for deletions involving a parent below it, largest deletion
    # already on this side of this center, outer neighbor (price,tag).
    table = {}
    def stack(s,a,b,x):
        return table[s,a%n,b-a+1,x%n]

    @lru_cache(None)
    def bridge(s,a,b,c,d,final):
        # When guarded, a closed root has an inside and an outside side.
        sa = int(guarded) if final else s
        sb = 0 if final else s
        out = {}
        for x in range(a,b+1):
            for y in range(c,d+1):
                for idx,z,q,f in edges.get((s,x%n,y%n),()):
                    A = stack(sa,a,b,x)
                    B = stack(sb,c,d,y)
                    for (u,p,r,U,I,L,X),lft in A.items():
                        tmp = union(f,r)
                        if tmp is None:
                            continue
                        for (v,h,o,V,J,R,Y),rgt in B.items():
                            res = union(tmp,o)
                            if res is None:
                                continue
                            w,t = u+v+z,p^h^q
                            top, low = max(U,V,L,R),min(I,J)
                            if final:
                                if t != 1:
                                    continue
                                lam = max(top,pair(X,Y),w-low if low!=inf else -inf)
                                if guarded:
                                    if not (L >= 0 and L == lam):
                                        continue
                                elif lam >= 0:
                                    continue
                                key = w
                            else:
                                low = min(low,other(w,t,X),other(w,t,Y))
                                key = (w,t,res,top,low)
                            out.setdefault(key,lft+rgt+((s,idx),))
        return out

    def build(s,a,b,x):
        if a==b:
            return {(0,0,0,-inf,inf,-inf,None):()}
        out = {}
        for left,right in ((a+2,b),(a,b-2)):
            if left<=x<=right:
                out.update(stack(s,left,right,x))
        for left in range(a+1,x+1,2):
            for right in range(b-1,x-1,-2):
                A = stack(s,left,right,x)
                if not A:
                    continue
                B = bridge(s,a,left-1,right+1,b,False)
                for (u,p,r,U,I,L,X),old in A.items():
                    for (v,h,o,V,J),child in B.items():
                        res = union(r,o)
                        if res is None:
                            continue
                        Y = (v,h)
                        key = (u+v,p^h,res,max(U,V),min(I,J),max(L,pair(X,Y)),Y)
                        out.setdefault(key,old+child)
        return out

    for length in range(1,n,2):
        for s in range(len(lists)):
            for a in range(n):
                for x in range(a,a+length):
                    table[s,a,length,x%n] = build(s,a,a+length-1,x)
    best = None
    for a in range(n):
        for l in range(1,n,2):
            B = bridge(0,a,a+l-1,a+l,a+n-1,True)
            if B and (best is None or min(B)<best[0]):
                best = min(B),B[min(B)]
    bridge.cache_clear()
    table.clear()
    return best
