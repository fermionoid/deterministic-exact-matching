"""Exact integer matching with a small number of exceptional edges.

Standard library. Zero-based vertices in the supplied order. Edge IDs are
input positions. See signed.md for the proof and the scope of 'unknown'.
"""
from itertools import combinations
from math import comb


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b


def _inputs(n, edges, extra):
    if not isinstance(n, int) or n < 0:
        raise ValueError("nonnegative integer vertex count required")
    out = []
    for u, v, w in edges:
        if not all(isinstance(z, int) for z in (u, v, w)) or w not in (0, 1) or not (
                0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("expected loopless red/blue edges")
        out.append((min(u, v), max(u, v), w))
    fs = frozenset(extra)
    if any(not isinstance(i, int) or not 0 <= i < len(out) for i in fs):
        raise ValueError("invalid exceptional edge ID")
    return out, fs


def _cross(x, y):
    a, b, _ = x
    v, w, _ = y
    return a < v < b < w or v < a < w < b


def greedy_extra(edges):
    """Keep a noncrossing background, preferring shorter intervals."""
    edges = [(min(u, v), max(u, v), w) for u, v, w in edges]
    background = []
    extra = set()
    for i in sorted(range(len(edges)), key=lambda z: edges[z][1]-edges[z][0]):
        if any(_cross(edges[i], edges[j]) for j in background):
            extra.add(i)
        else:
            background.append(i)
    return extra


def _pair(i, j):
    if i > j:
        i, j = j, i
    return 1 << ((j * (j - 1)) // 2 + i)


def _factor(m, q, sign):
    """q + sign (linear and constant) = new_sign + sum of products, mod 2."""
    adj = [0] * m
    for j in range(m):
        row = (q >> (j*(j-1)//2)) & ((1 << j)-1)
        for i in bits(row):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    factors = []
    for i in range(m):
        if not adj[i]:
            continue
        j = next(bits(adj[i]))
        a, b = adj[i], adj[j]
        sign ^= a & b
        factors.append((a, b))
        for v in bits(a):
            adj[v] ^= b
        for v in bits(b):
            adj[v] ^= a
    return sign, factors


def correction(n, edges, fs, r, j, reduce=True):
    """Return an exact sign identity on the requested (r,j) layer.

    Quadratic pairs are triangular bit positions. The low m bits of sign
    are linear terms, bit m is the constant. No feasibility conclusion
    follows just from finding a low rank.
    """
    m = len(edges)
    h = [i for i in range(m) if i not in fs]
    q = sum(_pair(x,y) for x,y in combinations(h,2) if _cross(edges[x],edges[y]))
    if not q:
        return 0, []
    raw = _factor(m, q, 0)
    if not reduce:
        return raw
    inc = [[] for _ in range(n)]
    red = []
    for i,(x,y,w) in enumerate(edges):
        inc[x].append(i)
        inc[y].append(i)
        if w:
            red.append(i)
    # Products of edges that share an endpoint vanish on every matching.
    blocked = []
    for x,y,_ in edges:
        blocked.append(set(inc[x]) | set(inc[y]))
    pivots = {}
    def insert(z, l):
        while z:
            k = z.bit_length()-1
            if k not in pivots:
                pivots[k] = (z,l)
                return
            p,b = pivots[k]
            z ^= p
            l ^= b
    for ids, count in ((red,r), (sorted(fs),j)):
        mask = sum(_pair(x,y) for x,y in combinations(ids,2) if y not in blocked[x])
        if mask == q:
            return (comb(count,2)&1) << m, []
        insert(mask, (comb(count,2)&1) << m)
    for ids,count in [(red,r),(sorted(fs),j)] + [(v,1) for v in inc]:
        members = set(ids)
        for i in range(m):
            z = sum(_pair(i,e) for e in ids if e not in blocked[i])
            insert(z, ((count ^ (i in members)) & 1) << i)
    sign = 0
    for k in sorted(pivots, reverse=True):
        if q >> k & 1:
            p,l = pivots[k]
            q ^= p
            sign ^= l
    reduced = _factor(m, q, sign)
    return min((reduced, raw), key=lambda z: len(z[1]))


def _fourier(sign, pairs):
    if not pairs:
        yield sign,1
        return
    a,b = pairs[-1]
    for left,x in _fourier(sign,pairs[:-1]):
        yield left,x
        yield left^a,x
        yield left^b,x
        yield left^a^b,-x


def _adj(n,edges,fs,j):
    out=[[] for _ in range(n)]
    for e,(u,v,w) in enumerate(edges):
        if e not in fs:
            terms=[(0,1,0)]
        else:
            # Wedge two Vandermonde columns. The third entry gives the
            # positions where an existing mask contributes inversion parity.
            flip=(-1)**(u+v+1)
            terms=[]
            for a,b in combinations(range(2*j),2):
                c=(u+1)**a*(v+1)**b-(u+1)**b*(v+1)**a
                terms.append(((1<<a)|(1<<b),flip*c,(1<<b)-(1<<(a+1))))
        out[u].append((v,e,w,1,terms))
        out[v].append((u,e,w,-1,terms))
    return out


def _pf(n, adj, r, j, kept, signs):
    """Division-free elimination over the even exterior ring, one character."""
    h=n//2
    # Polynomial degree in the Pfaffian variable, then (red count, exterior).
    f=[{} for _ in range(h+1)]
    f[0][(0,0)]=1
    for a in range(0,n,2):
        b=a+1
        g=[p.copy() for p in f]
        state={}
        for degree in range(h):
            # Start the new head at every degree of the preceding product.
            if f[degree]:
                state[a]=f[degree]
            nxt={}
            for u,poly in state.items():
                for v,e,red,orientation,terms in adj[u]:
                    if v<b or not (kept>>e&1) or not terms:
                        continue
                    out=g[degree+1] if v==b else nxt.setdefault(v^1,{})
                    s=orientation
                    if v!=b and v%2: s=-s
                    if signs>>e&1: s=-s
                    for (w,mask),val in poly.items():
                        w1=w+red
                        if not val or w1>r or degree+1-w1>h-r:
                            continue
                        for pair,c,mid in terms:
                            if mask & pair: continue
                            key=(w1,mask|pair)
                            v1=s*c*val
                            if (mask&mid).bit_count()&1: v1=-v1
                            out[key]=out.get(key,0)+v1
            state=nxt
        f=g
    return f[h].get((r,(1<<(2*j))-1),0)


def _value(n,adj,r,j,kept,plan,m):
    linear, pairs = plan
    ans=0
    for s,v in _fourier(linear,pairs):
        if s>>m&1: v=-v
        ans+=v*_pf(n,adj,r,j,kept,s)
    val,rem=divmod(ans,1<<len(pairs))
    if rem or val<0:
        raise ArithmeticError("invalid signed coefficient")
    return val


def solve(n, edges, target, extra=(), budget=2, rank_cap=4, *, recover=True):
    """Return yes with an optional witness, no for a covered full range, else unknown.

    Set budget and rank_cap to None for complete but possibly exponential
    decision. Values are positive certificates, not counts of matchings.
    """
    if not isinstance(target,int):
        raise ValueError("integer target required")
    if any(v is not None and (not isinstance(v,int) or v<0) for v in (budget,rank_cap)):
        raise ValueError("invalid cap")
    edges,fs=_inputs(n,edges,extra)
    m=len(edges)
    h=n//2
    if n%2 or target<0 or target>h or n>2*m or len({x for e in edges for x in e[:2]})<n:
        return {"answer":"no","tested":[]}
    f_red=sum(edges[e][2] for e in fs)
    upper=min(target,f_red)+min(h-target,len(fs)-f_red)
    cap=upper if budget is None else min(upper,budget)
    tested=[]
    all_ids=(1<<m)-1
    for j in range(cap+1):
        plan=correction(n,edges,fs,target,j)
        rank=2*len(plan[1])
        if rank_cap is not None and rank>rank_cap:continue
        adj=_adj(n,edges,fs,j)
        v=_value(n,adj,target,j,all_ids,plan,m)
        tested.append((j,rank,v))
        if not v:continue
        ans={"answer":"yes","used":j,"tested":tested}
        if not recover:return ans
        kept=all_ids
        # Discard groups, splitting only when a group cannot be discarded.
        work=[(0,m)]
        while work:
            a,b=work.pop()
            if a>=b:continue
            smaller=kept & ~(((1<<(b-a))-1)<<a)
            if _value(n,adj,target,j,smaller,plan,m):
                kept=smaller
            elif b>a+1:
                t=(a+b)//2
                work.extend([(a,t),(t,b)])
        ids=list(bits(kept))
        if (sorted(x for e in ids for x in edges[e][:2])!=list(range(n))
            or sum(edges[e][2] for e in ids)!=target or len(set(ids)&fs)!=j):
            raise ArithmeticError("witness does not lift")
        ans["matching"]=ids
        return ans
    return {"answer":"no" if len(tested)==upper+1 else "unknown",
            "tested":tested,"upper":upper}
