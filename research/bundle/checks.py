"""Finite checks for the isolation and price lemmas. Python 3.11+, standard library.

These oracles enumerate tiny local tables. They do not implement the large
hash sieve or certify the asymptotic theorem. Run with assertions enabled.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random


def pmasks(n, edges):
    """All partial matchings grouped by exact covered vertex set."""
    out = defaultdict(list)
    def visit(i, covered, selected, cost):
        out[covered].append((selected, cost))
        for j in range(i, len(edges)):
            x, y, w = edges[j]
            bits = (1 << x) | (1 << y)
            if not covered & bits:
                visit(j+1, covered | bits, selected | (1 << j), cost+w)
    visit(0, 0, 0, 0)
    return out


def bits(mask):
    while mask:
        v = mask & -mask
        yield v.bit_length()-1
        mask -= v


def cycle_gains(m, n, edges):
    """From m to n. Parallel edges have distinct IDs."""
    pending = set(bits(m ^ n))
    groups = []
    while pending:
        todo = [pending.pop()]
        gain = 0
        mask = 0
        while todo:
            j = todo.pop()
            x, y, w = edges[j]
            gain += w if n >> j & 1 else -w
            mask |= 1 << j
            fresh = [i for i in pending if x in edges[i][:2] or y in edges[i][:2]]
            todo.extend(fresh)
            pending.difference_update(fresh)
        groups.append((mask, gain))
    return groups


def isolation(n, edges, seed, cnt):
    """Use exhaustive tables as an independent implementation of the score choice.

    Markers are never selected inside a region. Grouping by the actual covered
    set subsumes every feasible assignment of top and hole states. Supplied
    hole coverage adds only a common constant to the slope at a fixed split.
    """
    rng = Random(seed)
    pm = pmasks(n, edges)
    m = len(edges)
    size = m+n
    leaves = list(range(size))
    rng.shuffle(leaves)
    cases = [(row, vals) for row, vals in pm.items() if len(vals)>1]
    @lru_cache(None)
    def value(mask):
        return sum(edges[e][2] for e in bits(mask))
    @lru_cache(None)
    def covered(mask):
        return sum((1 << edges[e][0]) + (1 << edges[e][1]) for e in bits(mask))
    scores = [0]*size
    supports = [(1 << i) + (1 << j) for i,j,w in edges] + [1 << v for v in range(n)]
    def side_code(items):
        x = y = 0
        for i, b in enumerate(supports):
            if i in items: x |= b
            else: y |= b
        return x & y
    def score(mask):
        return sum(scores[j] for j in bits(mask))
    def make(tree):
        if len(tree)==1:
            i=tree[0]
            mask = 1 << i if i < m else 0
            return set(tree), mask, {mask}
        l, lm, lh = make(tree[:len(tree)//2])
        r, rm, rh = make(tree[len(tree)//2:])
        mask=lm | rm
        holes = {0} | lh | rh
        ranges = {mask ^ hole for hole in holes}
        lb, rb = side_code(l), side_code(r)
        def slope(z):
            return (size+1)*(((covered(z & lm) & lb) << n) + (covered(z & rm) & rb)) + value(z & lm)
        forbid = set()
        tables=[]
        for _,vals in cases:
            if not any(not a & ~mask for a,_ in vals):continue
            for region in ranges:
                tab = defaultdict(list)
                for e,w in vals:
                    if not e & ~region:tab[w].append(e)
                for choices in tab.values():
                    if len(choices)<2: continue
                    cnt["region_tie_tests"]+=1
                    tables.append(choices)
                    lines = defaultdict(list)
                    for e in choices:
                        # These tiny instances have identity scalar statistics.
                        sl = slope(e)
                        key = sl, value(e & lm), value(e & rm)
                        lines[key].append(score(e))
                    ls = [(key[0],max(v)) for key,v in lines.items()]
                    for (a,b),(c,d) in combinations(ls,2):
                        if a!=c and (d-b)%(a-c)==0:
                            forbid.add((d-b)//(a-c))
        q=0
        while q in forbid:q+=1
        cnt['positive_merges']+=int(q>0)
        # Distribute each merge score to the actual item leaves.
        for i in l:scores[i]+=q*((size+1)*((supports[i]&lb)<<n) + (edges[i][2] if i<m else 0))
        for i in r:scores[i]+=q*(size+1)*(supports[i]&rb)
        for choices in tables:
            val=[score(e) for e in choices]
            assert val.count(max(val))==1
        return l|r,mask,holes|{mask}
    make(leaves)
    cnt["trees"]+=1
    full=(1<<n)-1
    vals=pm[full]
    best={}
    for x,w in vals:
        z=score(x)
        if w not in best or z>best[w][0]:best[w]=z,x
    for w,(opt,_) in best.items():
        assert sum(t==w and score(e)==opt for e,t in vals)==1
    return {w:val[0] for w,val in best.items()}


def scalar_check(tables, cnt):
    """Check every optimum and the shared-price offset menus by rational arithmetic."""
    costs=[tuple(x) for x in tables]
    best=defaultdict(list)
    thresholds=set()
    for f in tables:
        for a,b in combinations(f,2):
            thresholds.add(Fraction(f[b]-f[a],b-a))
    if not thresholds:thresholds={Fraction(0)}
    prices=sorted(thresholds)
    prices+= [prices[0]-1,prices[-1]+1]
    D=max(max(f)-min(f) for f in tables)
    D=max(1,D)
    for ys in product(*costs):
        s=sum(y for y in ys)
        w=sum(f[y] for y,f in zip(ys,tables))
        if not best[s] or w>best[s][0][0]:best[s]=[(w,ys)]
        elif w==best[s][0][0]:best[s].append((w,ys))
    cover={}
    for p in prices:
        loc=[]
        for f in tables:
            pairs=[(f[y]-p*y,y) for y in f]
            m=max(pairs)[0]
            loc.append(sorted(y for v,y in pairs if v==m))
        low=sum(z[0] for z in loc)
        high=sum(z[-1] for z in loc)
        for s in best:
            if s in cover or s<low or s>high:continue
            near=[z[0] for z in loc]
            for i,z in enumerate(loc):
                if sum(near)>=s:break
                near[i]=z[-1]
            assert abs(sum(near)-s)<=D
            cover[s]=loc,tuple(near)
    for t,opts in best.items():
        loc,v=cover[t]
        for _,opt in opts:
            ds=[x-y for x,y in zip(v,opt) if x!=y]
            # Remove zero-sum sublists. Reversing one preserves local optimality.
            while ds:
                mask=next((m for m in range(1,1<<len(ds)) if sum(ds[i] for i in bits(m))==0),0)
                if not mask:break
                ds=[d for j,d in enumerate(ds) if not (mask>>j&1)]
                cnt["neutral_removals"]+=1
            assert len(ds)<=2*D
            assert max(abs(x-ys[0]) for x,ys in zip(opt,loc))<=3*D*D+D
            cnt["scalar_optima"]+=1
            cnt["nonzero_offsets"]+=int(any(x not in ys for x,ys in zip(opt,loc)))
            cnt["scalar_multiway_ties"]+=int(sum(len(ys)>1 for ys in loc)>1)
    cnt["scalar_products"]+=1


def hub(d):
    """The unexpanded two-hub graph with affine integer edge costs."""
    x,y=2*d,2*d+1
    return (2*d+2, [(i,(i+1)%d,d-1-i) for i in range(d)]
            +[(i,d+i,0) for i in range(d)]
            +[(x,d+i,i) for i in range(d)]+[(y,d+i,0) for i in range(d)])


def complete(n,edges):
    incident=[[] for _ in range(n)]
    for j,(x,y,w) in enumerate(edges):
        incident[x].append((y,j));incident[y].append((x,j))
    def visit(used,mask,v):
        if used==(1<<n)-1:
            yield mask,v
            return
        i=next(bits(((1<<n)-1)^used))
        for j,e in incident[i]:
            if not (used>>j&1):
                yield from visit(used|(1<<i)|(1<<j),mask|(1<<e),v+edges[e][2])
    return list(visit(0,0,0))


def price_box(inequalities):
    """Find an integral solution of price bounds on x,y,x+y if possible."""
    low=[-10**12]*3
    high=[10**12]*3
    for dx,dy,r in inequalities:
        if dx==dy==0:
            if r>0:return None
            continue
        i=2 if dx and dy else (0 if dx else 1)
        if (dx or dy)>0:low[i]=max(low[i],r)
        else:high[i]=min(high[i],-r)
    if any(x>y for x,y in zip(low,high)):return None
    left=max(low[2],low[0]+low[1])
    if left>min(high[2],high[0]+high[1]):return None
    x=max(low[0],left-high[1])
    return x,left-x


def hex_check(d,rng,cnt):
    """Every exact optimum of independent hub regions admits one common vector price."""
    n,edges=hub(d)
    base=complete(n,edges)
    assert len(base)==2*d
    assert set(w for x,w in base)=={0,d-1,d}
    phi={0:(0,0),1:(1,0),d-1:(0,1),d:(1,1)}
    for x in list(phi):phi[-x]=tuple(-z for z in phi[x])
    for (x,w),(y,z) in combinations(base,2):
        gains=cycle_gains(x,y,edges)
        assert len(gains)==1 and gains[0][1]==z-w
        cnt['hub_flips']+=1
    loc=[]
    for _ in range(6):
        # Rational scores are integral here. Physical labels can be reversed.
        sign=rng.choice((-1,1))
        cost=[rng.randrange(-64,65) for _ in edges]
        table={}
        for x,w in base:
            y=sign*w
            table[y]=max(table.get(y,-10**9),sum(cost[i] for i in bits(x)))
        loc.append(table)
    sols=defaultdict(list)
    for p in product(*[list(f) for f in loc]):
        t=sum(p)
        z=sum(f[x] for x,f in zip(p,loc))
        if not sols[t] or z>sols[t][0][0]:sols[t]=[(z,p)]
        elif z==sols[t][0][0]:sols[t].append((z,p))
    for choices in sols.values():
        for _,p in choices:
            constraints=[]
            for x,f in zip(p,loc):
                sx,sy=phi[x]
                for y,score in f.items():
                    tx,ty=phi[y]
                    constraints.append((tx-sx,ty-sy,score-f[x]))
            price=price_box(constraints)
            assert price is not None
            assert all(dx*price[0]+dy*price[1]>=gain for dx,dy,gain in constraints)
            cnt["two_price_optima"]+=1
            lo=max([Fraction(g,dx+(d-1)*dy) for dx,dy,g in constraints if dx+(d-1)*dy>0],default=-10**11)
            hi=min([Fraction(g,dx+(d-1)*dy) for dx,dy,g in constraints if dx+(d-1)*dy<0],default=10**11)
            cnt["one_price_misses"]+=int(lo>hi)
    cnt["hub_products"]+=1


def run(kind,seed,count):
    assert __debug__
    rng=Random(seed)
    cnt=Counter()
    if kind=="isolation":
        e=list(combinations(range(4),2))
        for i in range(seed,seed+count):
            x=i;edges=[]
            for a,b in e:
                x,c=divmod(x,3)
                if c:edges.append((a,b,c-1))
            isolation(4,edges,i,cnt)
    elif kind=="trees":
        for j in range(count):
            edges=[(x,y,rng.randrange(2)) for x,y in combinations(range(6),2) if rng.random()<.72]
            if edges:edges.append(tuple(edges[0]))
            isolation(6,edges,rng.randrange(10**8),cnt)
    elif kind=="scalar":
        for j in range(count):
            # Each abstract region is a pair with parallel weighted edges,
            # realizable using private odd paths for nonnegative red costs.
            fc=[]
            for i in range(6):
                weights=sorted(rng.sample(range(8),rng.randrange(2,5)))
                fc.append({v:rng.randrange(4 if j%2 else 55) for v in weights})
            scalar_check(fc,cnt)
    elif kind=="hex":
        for j in range(count):hex_check(rng.randrange(4,21),rng,cnt)
    else:raise ValueError(kind)
    return dict(cnt)


if __name__=='__main__':
    import sys
    print(run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3])))
