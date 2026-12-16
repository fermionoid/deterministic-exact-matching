"""Lowest-price Pfaffian test for Exact Matching. See leading.md.

This module never guesses a set of exceptional edges. Rank zero after
pruning gives a polynomial decision algorithm, even when the crossing
rank on the entire target layer is high. Python 3.11+, standard library.
"""
from itertools import combinations
from math import comb, gcd
from signed import _factor, _inputs, _pair, _cross


def _prices(n, edges, price):
    if price is None:
        price = [(v-u)*(n-v+u) for u,v,_ in edges]
    else:
        price = list(price)
    if len(price) != len(edges) or any(not isinstance(x,int) for x in price):
        raise ValueError("one integer price per edge")
    # Both colour counts are fixed, so each colour permits a constant shift.
    mins = [min((p for p,(_,_,w) in zip(price,edges) if w==c), default=0)
            for c in (0,1)]
    q = [p-mins[w] for p,(_,_,w) in zip(price,edges)]
    scale = gcd(*q) or 1
    return [p//scale for p in q]


def _prune(n, edges, price, r):
    """Pairs impossible at minimum price. Parallel edges retain separate IDs."""
    lookup = {}
    for i,e in enumerate(edges):
        lookup[e] = min(price[i],lookup.get(e,price[i]))
    keep = [i for i,e in enumerate(edges) if lookup[e]==price[i]]
    es = [edges[i] for i in keep]
    p = [price[i] for i in keep]
    inc = [[] for _ in range(n)]
    red = []
    for i,(u,v,w) in enumerate(es):
        inc[u].append(i)
        inc[v].append(i)
        if w:
            red.append(i)
    bans = [set(inc[u]) | set(inc[v]) for u,v,_ in es]
    h = n//2
    count = 0
    arith = 0
    for i,j in combinations(range(len(es)),2):
        if j in bans[i]:
            continue
        u,v,c = es[i]
        x,y,d = es[j]
        if c+d > r or 2-c-d > h-r:
            arith += 1
        else:
            cheaper = False
            for a,b in ((x,y),(y,x)):
                for w in range(max(0,c+d-1),min(1,c+d)+1):
                    left = lookup.get((min(u,a),max(u,a),w))
                    right = lookup.get((min(v,b),max(v,b),c+d-w))
                    if left is not None and right is not None and left+right < p[i]+p[j]:
                        cheaper = True
                        break
                if cheaper:
                    break
            if not cheaper:
                continue
            count += 1
        bans[i].add(j)
        bans[j].add(i)
    return keep,es,p,inc,red,bans,count,arith


def _compress(edges, inc, red, bans, r, *, relations=True):
    """Reduce the sign modulo equalities valid at a cheapest target matching."""
    m=len(edges)
    cross=sum(_pair(i,j) for i,j in combinations(range(m),2)
              if j not in bans[i] and _cross(edges[i],edges[j]))
    if not cross:
        return 0,[]
    raw=_factor(m,cross,0)
    if not relations:
        return raw
    piv={}
    def put(z, l):
        while z:
            k=z.bit_length()-1
            if k not in piv:
                piv[k]=z,l
                break
            a,b=piv[k]
            z^=a
            l^=b
    # Degree-two red bit, then degree-one equations times each edge variable.
    put(sum(_pair(i,j) for i,j in combinations(red,2) if j not in bans[i]),
        (comb(r,2)%2)<<m)
    for group,val in [(red,r)]+[(s,1) for s in inc]:
        group=set(group)
        for i in range(m):
            put(sum(_pair(i,j) for j in group if j not in bans[i]),
                ((val+int(i in group))%2)<<i)
    lin=0
    for k in sorted(piv,reverse=True):
        if (cross>>k)&1:
            z,l=piv[k]
            cross^=z
            lin^=l
    return min((raw,_factor(m,cross,lin)),key=lambda p:len(p[1]))


def _coefficient(vertices, edges, shifts, signs, target, restrict=None):
    """Signed integer evaluation, with prices represented by binary shifts.

    If restrict is provided it lists allowed IDs at the first active vertex.
    No change of sign plan or of price is made during witness extraction.
    """
    n=len(vertices)
    h=n//2
    if not (0<=target<=h):
        return 0
    if not n:
        return 1
    number={v:i for i,v in enumerate(vertices)}
    adj=[[] for _ in vertices]
    # Count the rarer colour in this particular evaluation.
    flip=target>h-target
    if flip:
        target=h-target
    for i,(u,v,w) in enumerate(edges):
        if u not in number or v not in number:
            continue
        a,b=number[u],number[v]
        if restrict is not None and a==0 and i not in restrict:
            continue
        s=-1 if (signs>>i)&1 else 1
        adj[a].append((b,w^flip,s,shifts[i]))
        adj[b].append((a,w^flip,-s,shifts[i]))
    if any(not x for x in adj):
        return 0
    # Product of the successive skew Schur factors, truncated at order h.
    f=[{} for _ in range(h+1)]
    f[0][0]=1
    for a in range(0,n,2):
        b=a+1
        g=[p.copy() for p in f]
        active={}
        for degree in range(h):
            if f[degree]:
                active[a]=f[degree]
            nxt={}
            low=max(0,degree+1-h+target)
            for u,pol in active.items():
                for v,w,s,shift in adj[u]:
                    if v<b:
                        continue
                    if v==b:
                        out=g[degree+1]
                    else:
                        out=nxt.setdefault(v^1,{})
                        if v%2:
                            s=-s
                    for t,c in pol.items():
                        j=t+w
                        if c and low<=j<=target:
                            out[j]=out.get(j,0)+((c if s==1 else -c)<<shift)
            active=nxt
        f=g
    return f[h].get(target,0)


def _isolate(vertices,edges,shifts,signs,target):
    """Bisect incident edges, preserving nonvanishing at every step."""
    chosen=[]
    while vertices:
        first=vertices[0]
        candidates=[e for e,(u,v,_) in enumerate(edges) if u==first and v in vertices]
        if not candidates:
            raise ArithmeticError("no partners in a nonzero expansion")
        while len(candidates)>1:
            i=len(candidates)//2
            left=candidates[:i]
            if _coefficient(vertices,edges,shifts,signs,target,set(left)):
                candidates=left
            else:
                candidates=candidates[i:]
        e=candidates[0]
        u,v,w=edges[e]
        chosen.append(e)
        target-=w
        vertices=[i for i in vertices if i!=u and i!=v]
    return chosen


def solve(n, edges, target, *, price=None, rank_cap=0, recover=True,
          relations=True, trials=1, cycle_width=None):
    """Return 'yes', 'no', or 'unknown' for the original integer question.

    If the residual binary rank exceeds rank_cap, at most trials character
    evaluations are used for a one-sided test. Passing rank_cap=None gives
    complete, possibly exponential decision. Custom prices must be in a
    small integer range. The runtime is polynomial in their spread.
    For a fixed nonnegative cycle_width, learn further pair exclusions
    using conflicts.py before sign correction. Keep the better rank.
    """
    if not isinstance(target,int) or not isinstance(trials,int) or trials<1:
        raise ValueError("integer target and positive integer trial count required")
    if rank_cap is not None and (not isinstance(rank_cap,int) or rank_cap<0):
        raise ValueError("invalid rank cap")
    original,_=_inputs(n,edges,())
    h=n//2
    if n%2 or not 0<=target<=h or n>2*len(original) or len({u for e in original for u in e[:2]})<n:
        return dict(answer='no',reason='size or isolated vertex')
    if n==0:
        return dict(answer='yes',matching=[],rank=0,tests=0)
    price=_prices(n,original,price)
    ids,es,p,inc,red,bans,count,arith=_prune(n,original,price,target)
    linear,factors=_compress(es,inc,red,bans,target,relations=relations)
    propagation={}
    if cycle_width is not None:
        from conflicts import strengthen
        propagation=strengthen(es,p,inc,bans,cycle_width)
        propagation['previous_rank']=2*len(factors)
        candidate=_compress(es,inc,red,bans,target,relations=relations)
        if len(candidate[1])<len(factors):
            linear,factors=candidate
    rank=2*len(factors)
    limit=1<<rank if rank_cap is None or rank<=rank_cap else min(trials,1<<rank)
    # At most prod of degrees, or max_degree^h choices by first-free expansion.
    width=h*max(map(len,inc)).bit_length()+1
    shifts=[x*width for x in p]
    info=dict(rank=rank,cheaper_pairs=count,impossible_colour_pairs=arith,
              removed_copies=len(original)-len(es),tests=0,**propagation)
    vertices=list(range(n))
    for signs,_ in _fourier_iter(linear,factors):
        info['tests']+=1
        z=_coefficient(vertices,es,shifts,signs,target)
        if z:
            info.update(answer='yes')
            if recover:
                pick=_isolate(vertices,es,shifts,signs,target)
                actual=sorted(ids[i] for i in pick)
                if (sorted(v for e in actual for v in original[e][:2])!=vertices
                        or sum(original[e][2] for e in actual)!=target):
                    raise ArithmeticError("unchecked lift")
                info['matching']=actual
            return info
        if info['tests']>=limit:
            break
    info['answer']='no' if info['tests']==1<<rank else 'unknown'
    return info


def _fourier_iter(linear,pairs):
    """Enumerate the Walsh characters iteratively, including the constant bit."""
    for k in range(1<<(2*len(pairs))):
        sign=linear
        coef=1
        for j,(a,b) in enumerate(pairs):
            x=(k>>(2*j))&3
            if x&1:sign^=a
            if x&2:sign^=b
            if x==3:coef=-coef
        yield sign,coef
