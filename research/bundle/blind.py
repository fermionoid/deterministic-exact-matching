"""A vertex-labelled rank-two test that needs no cell or edge IDs.

See blind.md for the promise giving a complete test over the integers.
One modular zero is inconclusive. Inputs to the evaluator are only an
order, a list of simple red/blue edges and a target. Python 3.11+.
"""
from collections import deque
from functools import lru_cache
from heapq import heapify, heappop, heappush
from math import isqrt, prod


@lru_cache(maxsize=12)
def primes(n):
    """Distinct odd primes in one dyadic interval."""
    if n < 1:
        return ()
    lo = 1 << max(3, (4*n*(n+1).bit_length()).bit_length())
    while True:
        stop = 2*lo
        ok = bytearray(b'\x01')*stop
        for p in range(2,isqrt(stop-1)+1):
            if ok[p]:
                first = p*p
                ok[first::p] = bytes((stop-1-first)//p+1)
        result = tuple(p for p in range(lo,stop) if ok[p])[:n]
        if len(result)==n:
            return result
        lo*=2


def table(n,edges,*,p=None,shift=None):
    """Restriction of a table fixed on every unordered pair before seeing G."""
    a=primes(n)
    if shift is None:
        if p is None:
            shift=prod(a)
        else:
            shift=1
            for t in a:
                shift=shift*t%p
    if p is None:
        return [a[u]*a[v]+shift for u,v,_ in edges]
    return [(a[u]*a[v]+shift)%p for u,v,_ in edges]


def shores(n,edges):
    adj=[[] for _ in range(n)]
    seen=set()
    for u,v,c in edges:
        if not (0<=u<n and 0<=v<n and u!=v and c in (0,1)):
            raise ValueError("expected a simple red/blue graph")
        pair=min(u,v),max(u,v)
        if pair in seen:
            raise ValueError("repeated edge")
        seen.add(pair)
        adj[u].append(v)
        adj[v].append(u)
    side=[None]*n
    possible=True
    for i in range(n):
        if side[i] is not None:
            continue
        side[i]=0
        queue=deque([i])
        counts=[0,0]
        while queue:
            u=queue.popleft()
            counts[side[u]]+=1
            for v in adj[u]:
                if side[v] is None:
                    side[v]=1-side[u]
                    queue.append(v)
                elif side[v]==side[u]:
                    raise ValueError("the sparse evaluator requires a bipartite graph")
        if counts[0]!=counts[1]:
            possible=False
    return side,possible


def _sign(order):
    seen=set()
    ans=1
    for i in range(len(order)):
        if i in seen:
            continue
        j=i
        while j not in seen:
            seen.add(j)
            j=order[j]
            if j!=i:
                ans=-ans
    return ans


def _det(n,positions,y,p):
    rows=[{} for _ in range(n)]
    cols=[set() for _ in range(n)]
    for i,j,c,w in positions:
        z=(w*y)%p if c else w
        if z:
            rows[i][j]=z
            cols[j].add(i)
    todo=[(len(line),i) for i,line in enumerate(rows)]
    heapify(todo)
    left,right=[],[]
    ans=1
    while todo:
        d,i=heappop(todo)
        row=rows[i]
        if row is None or len(row)!=d:
            continue
        if not d:
            return 0
        j=min(row,key=lambda k:(len(cols[k]),k))
        pivot=row[j]
        inv=pow(pivot,-1,p)
        ans=ans*pivot%p
        left.append(i)
        right.append(j)
        for k in row:
            cols[k].remove(i)
        for a in list(cols[j]):
            line=rows[a]
            mult=line[j]*inv%p
            for b,w in row.items():
                z=(line.get(b,0)-mult*w)%p
                if z:
                    line[b]=z
                    cols[b].add(a)
                else:
                    line.pop(b,None)
                    cols[b].discard(a)
            heappush(todo,(len(line),a))
        rows[i]=None
    return ans*_sign(left)*_sign(right)%p


def _row(d,k,p):
    """One row of the inverse Vandermonde matrix on 0,...,d."""
    poly=[1]
    fac=[1]
    for j in range(d+1):
        poly=[(a-j*b)%p for a,b in zip([0]+poly,poly+[0])]
        if j:
            fac.append(j*fac[-1]%p)
    for y in range(d+1):
        x=0
        for i in range(d+1,k,-1):
            x=(x*y+poly[i])%p
        yield y,(x*pow((-1)**(d-y)*fac[y]*fac[d-y],-1,p))%p


def probe(n,edges,target,*,p=1000003,shift=None):
    """Sparse bipartite determinant. p must be prime and exceed n/2."""
    es=list(edges)
    if not isinstance(n,int) or n<0 or not isinstance(target,int) or p<=n//2:
        raise ValueError('invalid order, target or interpolation field')
    side,balanced=shores(n,es)
    if not balanced or not 0<=target<=n//2:
        return dict(answer='no',reason='sizes',residue=0,nodes=0)
    pos=[0]*n
    count=[0,0]
    for i,b in enumerate(side):
        pos[i]=count[b]
        count[b]+=1
    w=table(n,es,p=p,shift=shift)
    vals=[]
    for (u,v,c),a in zip(es,w):
        if side[u]:
            u,v=v,u
        vals.append((pos[u],pos[v],c,a))
    degree=min(len({e[j] for e in vals if e[2]}) for j in (0,1))
    if target>degree:
        return dict(answer='no',reason='red degree',residue=0,nodes=0)
    ans=0
    calls=0
    for y,z in _row(degree,target,p):
        if z:
            calls+=1
            ans=(ans+z*_det(n//2,vals,y,p))%p
    return dict(answer='yes' if ans else 'unknown',residue=ans,nodes=degree+1,calls=calls)


if __name__=='__main__':
    import json,sys
    request=json.load(sys.stdin)
    print(json.dumps(probe(request['n'],request['edges'],request['target'])))
