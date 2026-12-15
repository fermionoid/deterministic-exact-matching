"""Exact checks of block clearing and coefficient-space propagation.
For these small instances we retain all earlier vertex registers, which
makes readout of all possible queries simpler. No rank oracle from elsewhere.
"""
from itertools import permutations,product,combinations
from collections import Counter,defaultdict
from math import gcd
from random import Random
rng=Random(10103)
def clean(a):
    return {x:y for x,y in a.items() if y}
def times(a,b):
    out=Counter()
    for i,x in a.items():
        for j,y in b.items():out[i+j]+=x*y
    return clean(out)
def sgn(L):
    return (-1)**sum(i>j for i,j in combinations(L,2))
def outer(matrix,vec):
    ans={}
    for (u,v),c in vec.items():
        for x,i,a in matrix[u]:
            for y,j,b in matrix[v]:
                ans.setdefault(x+y,Counter())[i,j]+=a*b*c
    return [clean(d) for d in ans.values()]
def basis(Vs):
    # keep an actual subset of coefficient columns, fraction-free.
    rows={}
    for V in Vs:
        r=V
        while r:
            x=min(r)
            if x not in rows:
                rows[x]=r;yield V;break
            b=rows[x]
            z=r[x];w=b[x]
            r=clean({i:w*r.get(i,0)-z*b.get(i,0) for i in r.keys()|b.keys()})
            c=gcd(*r.values())
            if c>1:r={i:v//c for i,v in r.items()}
def check(E):
    # Two source vertices, two cyclic blocks. Degrees are 0 and 1.
    # 2-bit slots for the exponent of each edge, plus one for z at the top.
    N=6;k=1;W=range(N);h=4
    Z=4**len(E)
    A={(i,j):Counter({0:int(i==j)}) for i,j in product(W,repeat=2)}
    for e,(i,j,c) in enumerate(E):A[i,j][4**e+c*Z]-=1
    def minor(rows,cols):
        val=Counter()
        for p in permutations(cols):
            term={0:sgn(p)}
            for i,j in zip(rows,p):
                term=times(term,clean(A[i,j]))
                if not term:break
            val.update(term)
        return clean(val)
    # Direct cofactors G[source,u] have row u and column source removed.
    direct=defaultdict(Counter)
    for u,s in product(W,range(2)):
        num=minor([v for v in W if v!=u],[v for v in W if v!=s])
        for mon,c in num.items():
            level,m=divmod(mon,Z)
            if level<=k:direct[u,2*level+s][m]=c*(-1)**(u+s)
    init={(s,s):{0:1} for s in range(2)}
    table=init
    V=[{(u,v):1 for u,v in product(init,repeat=2)}]
    accden={0:1}
    for base in (2,4):
        U=base+1
        def arc(i,j):
            return {4**e:1 for e,(a,b,c) in enumerate(E) if (a,b)==(i,j)}
        # Explicit adjugate of a two-vertex block, not the direct minors.
        adj={(base,base):clean(A[U,U]),(U,U):clean(A[base,base]),
             (base,U):arc(base,U),(U,base):arc(U,base)}
        tmp=Counter(times(adj[base,base],adj[U,U]))
        tmp.subtract(times(adj[base,U],adj[U,base]))
        D=clean(tmp)
        accden=times(accden,D)
        # Compare the two endpoint columns of the private-source matrix
        # with paths in this two-vertex block. Rank 2 needs different heads.
        rows=[(j,[{m+4**i:c for m,c in adj[j,v].items()} for v in (base,U)])
              for i,(a,j,f) in enumerate(E) if a<base and j in (base,U)]
        assert all(all(row) for j,row in rows)
        for (j,row),(l,other) in combinations(rows,2):
            assert (times(row[0],other[1])!=times(row[1],other[0]))==(j!=l)
        mat=defaultdict(list)
        for i,r in product(range(base),range(h)):
            mat[i,r].extend((m,(i,r),v) for m,v in D.items())
        for e,(tail,head,c) in enumerate(E):
            if tail<base and head in (base,U):
                for u,t in product((base,U),range(h-2*c)):
                    mat[tail,t].extend((m+4**e,(u,t+2*c),x)
                                       for m,x in adj[head,u].items())
        nxt=defaultdict(Counter)
        for key,v in table.items():
            for m,t,x in mat[key]:
                for b,c in v.items():nxt[t][m+b]+=x*c
        table={u:clean(poly) for u,poly in nxt.items() if clean(poly)}
        V=list(basis(vec for v in V for vec in outer(mat,v)))
    assert accden==minor(W,W)
    assert table==direct
    def key(q,r):
        u,shift=q
        return u,r-2*shift
    def get(k):
        return direct.get(k,{})
    count=yes=0
    qs=list(product(W,range(2)))
    # Includes duplicate queries: the two ordered products of the same
    # monomial must be collected before extracting a coefficient.
    for i,q in enumerate(qs):
        for p in qs[i:]:
            r2=False
            for a,b in combinations(range(h),2):
                x,y,u,v=key(q,a),key(p,b),key(q,b),key(p,a)
                exact=times(get(x),get(y))!=times(get(u),get(v))
                rep=any(row.get((x,y),0)!=row.get((u,v),0) for row in V)
                assert exact==rep,(E,q,p,a,b)
                count+=1;yes+=int(rep)
                r2|=rep
            if p==q:assert not r2
    return count,yes,len(V)
if __name__=="__main__":
    out=[]
    for it in range(20):
        E=[(2,3,0),(3,2,0),(4,5,0),(5,4,0),(0,2,0),(1,3,1),
           (0,5,1),(3,4,0)]
        for u,v in rng.sample([(1,4),(3,3),(5,5),(2,3),(3,4),(2,4),(4,5)],2):
            E.append((u,v,0 if u//2==v//2 else rng.randrange(2)))
        out.append(check(E))
    print("prefixes, order-two minors, nonzero, peak dimension",len(out),
          sum(x for x,y,z in out),sum(y for x,y,z in out),max(z for x,y,z in out))

