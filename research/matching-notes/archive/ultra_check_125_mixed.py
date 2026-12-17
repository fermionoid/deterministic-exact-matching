"""Independent finite checks. Use all partial matchings as a reference oracle.
No local imports. All prices are exact integers or fractions.
"""
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import combinations,product
from random import Random
from math import gcd
stats=Counter()
def indices(mask):
    while mask:
        i=mask&-mask
        yield i.bit_length()-1
        mask^=i
def rank(points):
    base=points[0]
    basis={}
    for x in points[1:]:
        r={e:(1 if x>>e&1 else -1) for e in indices(x^base)}
        while r:
            j=min(r)
            if j not in basis:basis[j]=r;break
            B=basis[j];a=r[j];b=B[j]
            r={i:q for i in r.keys()|B.keys() if (q:=b*r.get(i,0)-a*B.get(i,0))}
            if r:
                g=gcd(*r.values());r={i:t//g for i,t in r.items()}
    return len(basis)
def params(n,edges,points):
    seen=0
    H=0
    for f in points:H|=f
    c=0
    for i in range(n):
        if seen>>i&1:continue
        c+=1
        seen|=1<<i
        while True:
            t=seen
            for j in indices(H):
                u,v=edges[j];e=(1<<u)|(1<<v)
                if seen&e:seen|=e
            if t==seen:break
    return H,c,H.bit_count()-n+c-rank(points)
def dual(n,E,W,order):
    C=2*n*(1+max(map(abs,W)))+1
    a=[0]*n
    val=[C-w for w in W]
    mask=(1<<n)-1
    @lru_cache(None)
    def opt(S):
        if not S:return 0
        x=S&-S
        r=opt(S^x)
        for j,(u,v) in enumerate(E):
            e=(1<<u)|(1<<v)
            if e&x and e&S==e:r=max(r,val[j]+opt(S^e))
        return r
    for i in order:
        opt.cache_clear()
        a[i]=opt(mask)-opt(mask^(1<<i))
        assert a[i]>=0
        for j,e in enumerate(E):
            if i in e:val[j]-=a[i]
    lam=Counter()
    prev=0
    for t in sorted({w for w in val if w>0}):
        unseen=mask
        while unseen:
            Q=unseen&-unseen
            while True:
                old=Q
                for w,(u,v) in zip(val,E):
                    e=(1<<u)|(1<<v)
                    if w>=t and Q&e:Q|=e
                if old==Q:break
            unseen^=Q
            assert Q.bit_count()%2
            if Q.bit_count()>1:lam[Q]+=F(t-prev,2)
        prev=t
    return [F(C,2)-a[i]-sum(lam[S] for S in lam if S>>i&1) for i in range(n)],dict(lam)
def run(n,E,W,order=None,cert=None,demo=False):
    V=(1<<n)-1
    ep=[(1<<u)|(1<<v) for u,v in E]
    @lru_cache(None)
    def table(X):
        # Cover exactly all vertices in X once, allowing use of external endpoints.
        @lru_cache(None)
        def enum(L,available):
            if not L:return [0]
            x=L&-L
            return [t|1<<j for j,e in enumerate(ep) if x&e and e&available==e
                    for t in enum(L&~e,available^e)]
        return enum(X,V)
    @lru_cache(None)
    def cut(X):
        return sum(1<<i for i,e in enumerate(ep) if e&X and e&~X)
    @lru_cache(None)
    def inside(X):
        return sum(1<<i for i,e in enumerate(ep) if e&X==e)
    @lru_cache(None)
    def cost(f):return sum(W[i] for i in indices(f))
    FF=table(V)
    vals=sorted({cost(f) for f in FF})
    if len(vals)<2:return
    a=vals[0];g=vals[1]-a
    F0=[f for f in FF if cost(f)==a]
    H,c,b=params(n,E,F0)
    assert b>=0
    A,L=cert if cert is not None else dual(n,E,W,order if order!=None else range(n))
    assert sum(A)+sum(L.values())==a
    assert all(s.bit_count()%2 and L[s]>0 for s in L)
    assert all(s&t in (s,t,0) for s,t in combinations(L,2))
    slack=[W[i]-A[u]-A[v]-sum(L[s] for s in L if cut(s)>>i&1) for i,(u,v) in enumerate(E)]
    assert min(slack)>=0
    for f in FF:
        assert cost(f)==a+sum(slack[j] for j in indices(f))+sum(l*((cut(s)&f).bit_count()-1) for s,l in L.items())
    gaps=[min(cost(f) for f in FF if f&t==t)
          for t in {sum(1<<e for e in T) for f in FF for k in (1,2) for T in combinations(indices(f),k)}]
    assert min(t-a for t in gaps if t>a)==g
    stats["graphs"]+=1
    if b:stats["positive_b"]+=1
    if c>1:stats["disconnected"]+=1
    if H.bit_count()<len(E):stats["support_missing"]+=1
    h=F(g,4*(8+8*c+(1+4*c)*b*2**b))
    tau=F(g,8*c)
    z={s:sum(l for t,l in L.items() if t!=s and s&t==s) for s in L}
    breaks=sorted({F(0),h}|{v%h for s in L for v in (z[s],z[s]+L[s])})
    marked=[]
    for x,y in zip(breaks,breaks[1:]):
        alpha=(x+y)/2
        marked.append({s for s in L if z[s]+((alpha-z[s])%h)<z[s]+L[s]})
    for f in FF:
        assert min(sum((cut(s)&f).bit_count()-1 for s in T) for T in marked)<=F(cost(f)-a,h)
    for T in marked:
        stats["offsets"]+=1
        nodes=T|{V}
        parent={s:min((t for t in nodes if t!=s and t&s==s),key=int.bit_count) for s in L}
        own={s:parent[s] for s in L if s not in T}
        for X in nodes:
            if X!=V:
                keys={}
                for f in table(X):
                    D=f&cut(X)
                    u=cost(f&inside(X))
                    port=0
                    for j in indices(D):port|=ep[j]&X
                    direct=sum(slack[j] for j in indices(f&inside(X)))+sum(
                        L[s]*((f&cut(s)).bit_count()-1) for s in L if s&X==s)
                    rhs=u-sum(A[i] for i in indices(X^port))+sum(
                        L[s]*((s&port).bit_count()-1) for s in L if s&X==s)
                    assert rhs==direct and direct>=0
                    stats["formula5"]+=1
                    if (D,u) in keys:stats["same_key"]+=1
                    keys[D,u]=direct
            kids=[s for s in T if parent[s]==X]
            outside=V^X
            groups=kids+[1<<i for i in indices(X^sum(kids))]+([outside] if outside else [])
            N=len(groups);assert N%2==0
            pos={v:t for t,S in enumerate(groups) for v in indices(S)}
            loc=[(pos[u],pos[v]) for u,v in E]
            elig=[j for j,(u,v) in enumerate(loc) if u!=v]
            local=sum(1<<j for j in elig)
            rep=[f&local for f in F0]
            HX,cx,bx=params(N,loc,rep)
            assert HX==H&local and 0<=bx<=b and cx<=c
            mine={s:l for s,l in L.items() if own.get(s)==X}
            assert all(sum(l for s,l in mine.items() if S&s==S)<=h for S in groups)
            if mine:stats["unmarked_blocks"]+=1
            if outside in T:stats["complements"]+=1
            stats["local"]+=1
            # All possible single-port completions on both sides of a local edge.
            variants={}
            @lru_cache(None)
            def supplement(B,j):
                # For the parent side charge exactly sets assigned outside X.
                charged=[s for s in L if (s&X!=s or s==X)] if B==outside else [s for s in L if s&B==s]
                return {(cost(f&inside(B)),sum(slack[l] for l in indices(f&inside(B)))+
                         sum(L[s]*((f&cut(s)).bit_count()-1) for s in charged))
                        for f in table(B) if f&cut(B)==1<<j}
            aux=defaultdict(set)
            for j in elig:
                G1,G2=(groups[v] for v in loc[j])
                bags=[S for S in (G1,G2) if S in kids or S==outside]
                versions=set()
                for opt in product(*(supplement(B,j) for B in bags)):
                    raw=W[j]+sum(t[0] for t in opt)
                    fee=slack[j]+sum(t[1] for t in opt)
                    wrong=W[j]+sum(t[0] for B,t in zip(bags,opt) if outside not in bags or B==outside)
                    assert fee>=0
                    versions.add((raw,fee))
                    if fee<tau and (outside not in bags or (HX>>j&1 and not fee)):
                        aux[j].add((raw,wrong))
                variants[j]=versions
                if HX>>j&1:
                    assert any(fee==0 for w,fee in versions)
                    assert all(not fee or fee>=tau for w,fee in versions)
                elif any(fee<tau for w,fee in versions):stats["cheap_non_support"]+=1
            @lru_cache(None)
            def pms(rem):
                if not rem:return [0]
                k=(rem&-rem).bit_length()-1
                return [f|1<<j for j in elig if k in loc[j] and all(rem>>x&1 for x in loc[j])
                        for f in pms(rem^sum(1<<x for x in loc[j]))]
            full=(1<<N)-1
            ac=set()
            for r in pms(full):
                phi=sum(l*((r&cut(s)).bit_count()-1) for s,l in mine.items())
                if r&~HX==0:assert phi==0
                for opts in product(*(variants[j] for j in indices(r))):
                    w=sum(t[0] for t in opts)
                    assert w==a+phi+sum(t[1] for t in opts) and w in vals
                    if all(t[1]<tau for t in opts):assert w==a
                    stats["glued"]+=1
                for opts in product(*(aux[j] for j in indices(r))):
                    ac.add((sum(t[0] for t in opts),sum(t[1] for t in opts)))
            assert ac and all(w==a for w,_ in ac)
            if len({wrong for _,wrong in ac})>1:stats["bad_reading"]+=1
            if demo and X==31:print("K6",A,L,"a g c b",a,g,c,b,"raw vs missing child",sorted(ac))
            # Take each real solution, replace the cheap residual matching
            # with all alternatives on the deleted graph, and recheck the table.
            truth={(f&cut(X),cost(f&inside(X))) for f in table(X)}
            checked=set()
            for f in FF:
                r=f&local
                forced=0
                for B in kids+([outside] if outside else []):
                    q=f&cut(B)
                    assert q and q&r==q and q.bit_count()%2
                    if B==outside or q.bit_count()>1:forced|=q
                if outside and kids and any(f&cut(B)&cut(outside) for B in kids):stats["through_parent"]+=1
                if any((f&cut(B)).bit_count()>1 for B in kids):stats["multi_child"]+=1
                if outside and (f&cut(outside)).bit_count()>1:stats["multi_parent"]+=1
                rem=full
                for j in indices(forced):
                    for t in loc[j]:rem&=~(1<<t)
                actual=0
                totalfee=0
                for j in indices(r&~forced):
                    val=W[j]
                    assert all(rem>>t&1 for t in loc[j])
                    for t in loc[j]:
                        B=groups[t]
                        assert B!=outside
                        if B in kids:val+=cost(f&inside(B))
                    fee,=[y for x,y in variants[j] if x==val]
                    totalfee+=fee
                    if fee>=tau:
                        for t in loc[j]:rem^=1<<t
                    else:
                        assert (val,val) in aux[j]
                        actual+=val
                assert totalfee<=cost(f)-a and rem.bit_count()%2==0
                base=cost(f&inside(X))-actual
                state=(rem,base,f&cut(X))
                if state in checked:continue
                checked.add(state)
                possible={sum(t[0] for t in opts) for q in pms(rem)
                          for opts in product(*(aux[j] for j in indices(q)))}
                assert actual in possible
                assert all((f&cut(X),base+w) in truth for w in possible)
                if len(possible)>1:stats["residual_many"]+=1
                stats["replacement"]+=1
    table.cache_clear()
    inside.cache_clear()
    cut.cache_clear()
    cost.cache_clear()

def main():
    E=list(combinations(range(6),2))
    run(6,E,[int(i<3) for i,j in E],order=(5,0,1,2,3,4),demo=True)
    run(6,E+[(1,2)],[int(i<3) for i,j in E]+[2],order=(5,0,1,2,3,4),demo=True)
    # Two priced complementary cuts and duplicate edge IDs. Both sides multi-cross.
    for z in (0,2,999):
        n=6;V=(1<<n)-1
        E=list(combinations(range(n),2))+[(0,4),(0,4),(1,2)]
        A=[-11,19,22,-(1<<128),-3,4]
        L={7:17,V^7:12}
        W=[A[i]+A[j]+29*(i<3<=j) for i,j in E]
        W[-1]+=z
        run(n,E,W,cert=(A,L))
    # Small unmarked sets and cheap unsupported edges, available after deletion.
    for t in (0,1,2):
        n=8
        E=[(0,1),(2,3),(4,5),(6,7),(0,2),(1,4),(3,6),(5,7),(0,4),(1,6),(0,1)]
        A=[0,2,-2,1,0,0,0,-1]
        L={7:1,31:2,127:2000}
        W=[A[i]+A[j]+sum(l for s,l in L.items() if (s>>i^s>>j)&1)
           +(100000 if h in (6,7,9) else t*(h>=4 and h!=10)) for h,(i,j) in enumerate(E)]
        run(n,E,W,cert=(A,L))
    # A cheap residual can have two costs when an expensive edge is removed.
    run(4,[(0,1),(2,3),(0,2),(0,2),(1,3)],[0,0,1,2,100],cert=([0]*4,{}))
    # Petersen spectrum gives equality 8h for a pair of complementary sets.
    E=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)]
    run(10,E,[0]*10+[2]*5,cert=([0]*10,{31:1,992:1}))
    rng=Random(125)
    for n,repeat in [(4,24),(6,110),(8,110),(10,60)]:
        for it in range(repeat):
            E=[(i,i+1) for i in range(0,n,2)]
            E.extend(e for e in combinations(range(n),2) if e not in E and rng.random()<(0.58 if n<10 else 0.30))
            E+=[rng.choice(E) for _ in range(it%3)]
            W=[rng.choice([0,0,1]) if it%2 else rng.randint(-5,6) for _ in E]
            run(n,E,W,order=rng.sample(range(n),n))
    print(dict(stats))
if __name__=="__main__":main()

