"""Independent path contraction on the materialized graph. See fullrank.md."""
from collections import Counter,defaultdict
from itertools import product,permutations,combinations
from functools import lru_cache
from math import prod

from fullrank import Instance, charge, wanted, amplify
from palette import coefficient
from test_response import enumerate_pm


def arithmetic(bound):
    tests=0
    for h in range(2,bound+1):
        options=[(k,r) for k in range(h+1) for r in range(k+1)]
        total=Counter(charge(h,i,j,a,b) for (i,a),(j,b) in product(options,repeat=2))
        for r,c,(j,z) in product(range(h+1),range(2),[(0,0),(1,0),(1,1)]):
            code=charge(h,*wanted(h,r,c,j,z))
            assert total[code]==1 and 3<=36*h*h-code
            tests+=1
    return tests


def reduce_paths(n,es):
    """Discover chains using only the graph, without generator annotations."""
    inc=[[] for _ in range(n)]
    for i,(a,b,_) in enumerate(es):
        inc[a].append((b,i))
        inc[b].append((a,i))
    keep={x for x in range(n) if len(inc[x])!=2}
    seen=set()
    paths=[]
    for start in sorted(keep):
        for x,i in inc[start]:
            if i in seen:
                continue
            route=[i]
            internal=[]
            while x not in keep:
                internal.append(x)
                (v,j),(u,k)=inc[x]
                x,i=(v,j) if j!=i else (u,k)
                route.append(i)
            assert start!=x
            seen.update(route)
            paths.append((start,x,route,internal))
    assert len(seen)==len(es)
    odd=[]
    for a,b,route,internal in paths:
        if len(route)%2==0:
            t=internal[0]
            keep.add(t)
            odd.append((min(a,t),max(a,t),route[:1],[]))
            a,route,internal=t,route[1:],internal[1:]
        if a>b:
            a,b,route,internal=b,a,route[::-1],internal[::-1]
        odd.append((a,b,route,internal))
    place={v:i for i,v in enumerate(sorted(keep))}
    order=sorted(keep)+[v for _,_,_,nodes in odd for v in nodes]
    assert sorted(order)==list(range(n))
    visited=set()
    sign=1
    for u in range(n):
        if u in visited:continue
        v=u
        while v not in visited:
            visited.add(v)
            v=order[v]
            if v!=u:sign=-sign
    entries=[]
    for a,b,route,nodes in odd:
        on,off=route[::2],route[1::2]
        # The edge orientation is increasing in the ORIGINAL physical
        # indices. Reordering an internal pair reverses its contribution.
        verts=[a]+nodes+[b]
        desc=[x>y for x,y in zip(verts,verts[1:])]
        sign*=(-1)**sum(desc[1::2])
        entries.append((place[a],place[b],on,off,(-1)**sum(desc)))
    return len(keep),sign,entries


def check_polynomial(n,es,reduced,edits=(),*,signed=True):
    """Signed coefficient polynomial or ordinary generating function.

    All altered multipliers in this test are on active, not passive, segments.
    """
    order,sign,chains=reduced
    graph=defaultdict(Counter)
    shift=0
    for a,b,on,off,sgn in chains:
        assert not any(i in edits for i in off)
        base=sum(es[i][2] for i in off)
        shift+=base
        cost=sum(es[i][2] for i in on)-base
        val=prod(1+int(i in edits) for i in on)
        graph[a][b,cost]+=val*(sgn if signed else 1)
        graph[b][a,cost]+=val*(sgn if signed else 1)
    neighbors=[sum(1<<b for b in {j for (j,k),value in graph[a].items() if value})
               for a in range(order)]
    @lru_cache(maxsize=32768)
    def visit(mask):
        if not mask:return {0:1}
        # Branch on the fewest surviving choices, even when both shores
        # were sorted into separate groups in the labelled input.
        a=min((i for i in range(order) if mask>>i&1),
              key=lambda i: (neighbors[i]&mask).bit_count())
        view=1<<a
        out=Counter()
        for (b,inc),val in graph[a].items():
            if val and (mask>>b)&1:
                factor=val
                between=(view-1)^((1<<b)-1)
                if signed and (mask&between).bit_count()%2==0:
                    factor=-factor
                for k,v in visit((mask^view)^(1<<b)).items():
                    out[k+inc]+=factor*v
        return {k:v for k,v in out.items() if v}
    ans={k+shift:v*(sign if signed else 1) for k,v in visit((1<<order)-1).items()}
    visit.cache_clear()
    return ans


def example(k):
    if k in [0,1]:
        return 4,[(0,2,1),(1,3,1),(0,3,0),(1,2,0)],k,True
    if k==2:
        return 4,[(0,1,1),(0,2,0),(0,3,1)],1,False
    if k==3:
        return 4,[(i,j,(i+j)%2) for i,j in combinations(range(4),2)],2,False
    if k==4:
        return 4,[(0,2,0),(0,2,1),(1,3,0)],1,True
    if k==5:
        return 6,[(i,j+3,int(i==j)) for i,j in product(range(3),repeat=2)],1,True
    if k==6:
        return 6,[(i,j,(i+j)%2) for i,j in combinations(range(6),2)],1,False
    if k==7:
        return 8,[(i,j+4,int(i==j)) for i,j in product(range(4),repeat=2)],2,True
    raise ValueError(k)


def inspect(k):
    n,es,r,bip=example(k)
    inst=Instance(n,es,r,bip)
    nn,ee,T=inst.order,inst.edges,inst.target
    assert len(set((u,v) for u,v,c in ee))==len(ee)
    assert all(0<=u<v<nn for u,v,c in ee)
    if bip:
        assert all(inst.shore[u]!=inst.shore[v] for u,v,c in ee)
    adj=[[] for _ in range(nn)]
    for u,v,c in ee:adj[u].append(v);adj[v].append(u)
    seen=set()
    todo=[0]
    while todo:
        v=todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(adj[v])
    assert len(seen)==nn
    red=reduce_paths(nn,ee)
    raw=check_polynomial(nn,ee,red,signed=False)
    signed=check_polynomial(nn,ee,red)
    matches=[m for m in enumerate_pm(n,es) if sum(es[i][2] for i in m)==r]
    h=n//2
    assert len(signed)==1 and abs(signed[T-2*h*(6*h)-2*r])==((h+1)**2 if bip else 1),signed
    assert min(raw)<T<max(raw) and (T in raw)==bool(matches)
    out=dict(n=nn,m=len(ee),branch_vertices=red[0],target=T,exists=bool(matches),
             signed=sorted(signed.items()),edges_covered=0)
    if matches:
        covered=set()
        for pm in inst.cover(matches[0]):
            covered.update(pm)
        assert covered==set(range(len(ee)))
        edits=[inst.paths['real',0,e,0][0] for e in matches[0]]
        for i in range(h):
            assert T not in check_polynomial(nn,ee,red,edits[:i])
        value=check_polynomial(nn,ee,red,edits)[T]
        assert abs(value)==(h+1 if bip else 1)
        out.update(edges_covered=len(covered),revealed=value,edits=h)
    return out


def check_amplifier(k):
    nums=[]
    for j in range(k):
        rem=[i for i in range(k) if i!=j]
        val=0
        for perm in permutations(rem):
            if all(x!=i for i,x in enumerate(perm)):
                val+=(-1)**sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
        nums.append((-1)**j*val)
    assert nums==[1]*(k-1)+[2-k]
    n,es,r,bip=example(3)
    nn,ee,off=amplify(n,es,k)
    tests=0
    for w in ([1]*len(es),[2,3,0,5,7,11]):
        ww=[1]*len(ee)
        for i,a in enumerate(w):ww[off+k*k*i]=a
        for j in range(n//2+1):
            assert coefficient(nn,ee,ww,j)==coefficient(n,es,w,j)
            tests+=1
    return dict(k=k,cofactors=nums,comparisons=tests)


def orientations():
    # Three internally disjoint routes. Relabel all six physical vertices.
    es=[(0,1,0),(0,2,0),(2,3,0),(1,3,0),(0,4,1),(4,5,0),(1,5,0)]
    tests=0
    for perm in permutations(range(6)):
        g=[(min(perm[u],perm[v]),max(perm[u],perm[v]),z) for u,v,z in es]
        data=check_polynomial(6,g,reduce_paths(6,g))
        for r in [0,1]:
            assert data.get(r,0)==coefficient(6,g,[1]*len(g),r)
            tests+=1
    return tests


def run(kind,x):
    if kind=='orientations':return orientations()
    if kind=='codes':return arithmetic(x)
    if kind=='graph':return inspect(x)
    if kind=='amplify':return check_amplifier(x)
    raise ValueError(kind)


if __name__=='__main__':
    import json,sys
    print(json.dumps(run(sys.argv[1],int(sys.argv[2]))))
