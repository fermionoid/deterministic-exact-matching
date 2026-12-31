"""Independent contraction test. Parallel evaluation of every binary labelling and target.
The only optimization subroutine is enumeration of all perfect matchings by vertex deletion.
No reliance on any other project file.
"""
from itertools import combinations,product
from collections import Counter,defaultdict
from functools import lru_cache
from random import Random
from bisect import bisect_right


def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b


@lru_cache(None)
def layout(m):
    # Position 2*p+b corresponds to edge labels p, requested parity b.
    size=1<<(m+1)
    universe=(1<<size)-1
    columns=[]
    for i in range(m+1):
        period=1<<i
        block=(1<<period)-1
        columns.append((universe//((1<<(2*period))-1))*(block<<period))
    return universe,columns[0],columns[1:]


def adjacency(n,E):
    adj=[[] for _ in range(n)]
    for i,a,b in E:
        adj[a].append((b,i))
        adj[b].append((a,i))
    @lru_cache(None)
    def pms(live):
        if not live:
            return (0,)
        bit=live&-live
        u=bit.bit_length()-1
        ans=[]
        for v,i in adj[u]:
            if live>>v&1:
                for rest in pms(live^bit^(1<<v)):
                    ans.append((1<<i)|rest)
        return tuple(ans)
    return pms


def ordinary(n,edges):
    costs=[w for a,b,w in edges]
    pm=adjacency(n,tuple((i,a,b) for i,(a,b,w) in enumerate(edges)))
    table=[pm(((1<<n)-1)^(1<<v)) for v in range(n)]
    if not all(table):
        return None
    return [min(sum(costs[i] for i in bits(x)) for x in group) for group in table]


def check(n,edges,stats):
    m=len(edges)
    E=tuple((i,a,b) for i,(a,b,w) in enumerate(edges))
    w=[c for a,b,c in edges]
    U,B,P=layout(m)
    @lru_cache(None)
    def cost(x):
        return sum(w[i] for i in bits(x))
    @lru_cache(None)
    def tag(x):
        a=0
        for i in bits(x):
            a^=P[i]
        return a
    def hit(x):
        return U^B^tag(x)
    def shift(flags,flip):
        swapped=((flags&B)>>1)|((flags&(U^B))<<1)
        return flags^((flags^swapped)&flip)

    @lru_cache(None)
    def visit(n,E):
        V=(1<<n)-1
        pm=adjacency(n,E)
        ends={i:(a,b) for i,a,b in E}
        full={M:t for t in range(n) for M in pm(V^(1<<t))}
        refs=[]
        for t in range(n):
            choices=pm(V^(1<<t))
            assert choices,(n,E,t,'infeasible hole')
            best=min(map(cost,choices))
            refs.append([M for M in choices if cost(M)==best])
        A=cost(refs[0][0])
        assert all(cost(R[0])==A for R in refs),(n,E,'nonuniform child')
        stats['states']+=1
        values=sorted(set(map(cost,full)))
        table=defaultdict(int)
        for M in full:
            table[cost(M)]|=hit(M)
        oracle=[]
        flags=0
        for val in values:
            flags|=table[val]
            oracle.append(flags)
        if n==1:
            assert full=={0:0}
            return values,[hit(0)]
        beta=min(w[i] for i,a,b in E)
        for z,u0,v0 in E:
            if w[z]!=beta:
                continue
            for u,v in [(u0,v0),(v0,u0)]:
                for Pu,Pv in product(refs[u],refs[v]):
                    stats['roots']+=1
                    if len(refs[u])>1 or len(refs[v])>1:
                        stats['tied root choices']+=1
                    # Extract the path without simulating the moving-hole argument.
                    path=[u]
                    C=[]
                    diff=Pu^Pv
                    while path[-1]!=v:
                        a=path[-1]
                        i,=[j for j in bits(diff) if a in ends[j]]
                        diff^=1<<i
                        C.append(i)
                        path.append(ends[i][0]^ends[i][1]^a)
                    C.append(z)
                    s=len(C)//2
                    assert s>=1 and len(C)==2*s+1==len(set(path))==len(path)
                    assert all(w[i]==beta for i in C),(E,Pu,Pv,C,'expensive cycle edge')
                    stats['C of size '+str(len(C))]+=1
                    S=set(path)
                    D=V^sum(1<<t for t in S)
                    internal=[(i,a,b) for i,a,b in E if a in S and b in S]
                    exits=[(i,a,b) if a in S else (i,b,a) for i,a,b in E if (a in S)^(b in S)]
                    outside=sum(1<<i for i,a,b in E if a not in S and b not in S)
                    R=Pu&outside
                    assert R in pm(D) and cost(R)+s*beta==A
                    rings={path[h]:sum(1<<C[(h+2*j+1)%len(C)] for j in range(s)) for h in range(len(C))}
                    early=0
                    for t,Q in rings.items():
                        assert full[R|Q]==t and cost(R|Q)==A
                        early|=hit(R|Q)
                    late=U^early
                    for i in C:
                        assert not (late&(P[i]^P[z]))
                    def lose(Q,b):
                        j,=[i for i in bits(Q) if b in ends[i]]
                        return Q^(1<<j)
                    fixed=[]
                    for i,a,b in internal:
                        x=R|(1<<i)|lose(rings[a],b)
                        y=R|(1<<i)|lose(rings[b],a)
                        assert full[x] in S and full[y] in S and cost(x)==cost(y)==A+w[i]-beta
                        assert not (late&(tag(x)^tag(y)))
                        fixed.append(x)
                    alternatives=[]
                    for i,a,x in exits:
                        for j,b,y in exits:
                            if a==b or x==y:
                                continue
                            allL=pm(D^(1<<x)^(1<<y))
                            if not allL:
                                continue
                            optimum=min(map(cost,allL))
                            opts=[]
                            for L in allL:
                                if cost(L)!=optimum:
                                    continue
                                ab=L|(1<<i)|(1<<j)|lose(rings[a],b)
                                ay=L|(1<<i)|rings[a]
                                assert full[ab] in S and full[ay]==y
                                assert cost(ay)<=cost(ab)
                                opts.append((ab,ay))
                            stats['exit calls']+=1
                            stats['tied L calls']+=len(opts)>1
                            alternatives.append(opts)
                    rem=list(bits(D))
                    vert={a:i for i,a in enumerate(rem)}
                    zz=len(rem)
                    smaller=tuple((i,vert.get(a,zz),vert.get(b,zz)) for i,a,b in E if a not in S or b not in S)
                    vals,hits=visit(zz+1,smaller)
                    assert vals[0]==A-s*beta
                    target_change=P[z] if s%2 else 0
                    # Every child witness and every allowed expansion at an unmatched z.
                    pm2=adjacency(zz+1,smaller)
                    to_port={i:a for i,a,x in exits}
                    for child_hole in range(zz+1):
                        for L in pm2(((1<<(zz+1))-1)^(1<<child_hole)):
                            ports=S if child_hole==zz else [next(to_port[i] for i in bits(L) if i in to_port)]
                            for a in ports:
                                M=L|rings[a]
                                assert full[M]==(a if child_hole==zz else rem[child_hole])
                                assert cost(M)==cost(L)+s*beta
                                assert not (late&(tag(M)^tag(L)^target_change))
                    for budget,want in zip(values,oracle):
                        got=early
                        for x in fixed:
                            if cost(x)<=budget:
                                got|=hit(x)
                        for opts in alternatives:
                            # Each call may choose any optimum L. The two candidates
                            # of that call are tested using the SAME L.
                            certain=U
                            for ab,ay in opts:
                                one=0
                                if cost(ab)<=budget:
                                    one|=hit(ab)
                                if cost(ay)<=budget:
                                    one|=hit(ay)
                                certain&=one
                            got|=certain
                        k=bisect_right(vals,budget-s*beta)-1
                        if k>=0:
                            got|=shift(hits[k],target_change)&late
                        stats['branch budgets']+=1
                        if got!=want:
                            bit=next(bits(got^want))
                            raise AssertionError((edges,n,E,z,Pu,Pv,budget,bit//2,bit%2))
        # Induction is justified by the comparisons for every root, target and budget above.
        return values,oracle
    visit(n,E)
    stats['top graphs']+=1
    stats['top label and target assignments']+=1<<(m+1)
    visit.cache_clear()
    tag.cache_clear()
    cost.cache_clear()


def exhaustive():
    for n in [1,3,5]:
        stats=Counter()
        pairs=list(combinations(range(n),2))
        alphabet=(None,-1,0,1) if n<=3 else (None,0)
        for weights in product(alphabet,repeat=len(pairs)):
            E=[(a,b,w) for (a,b),w in zip(pairs,weights) if w is not None]
            h=ordinary(n,E)
            if h and len(set(h))==1:
                check(n,E,stats)
        print('simple n',n,dict(stats),flush=True)
    stats=Counter()
    pool=[(a,b,c) for a,b in combinations(range(3),2) for c in (-1,0,1)]
    for m in (3,4):
        for E in product(pool,repeat=m):
            h=ordinary(3,E)
            if h and len(set(h))==1:
                check(3,E,stats)
    print('ordered parallel',dict(stats),flush=True)


if __name__=='__main__':
    exhaustive()
