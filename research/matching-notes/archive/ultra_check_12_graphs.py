"""Stress examples built by splitting vertices and pasting Petersen / K4 pieces.
Enumerate all edge-numbered PMs, solve all binary singleton tests at once, and
measure forcing directly. No use of the theorem in these checks.
"""
from collections import Counter
from itertools import combinations,product
from functools import lru_cache
from random import Random
from ultra_check_12_petersen import E as P


def ids(v):
    while v:
        w=v&-v
        yield w.bit_length()-1
        v-=w


def size(x):return bin(x).count('1')


class Graph:
    def __init__(self,n,E):
        self.E=list(E)
        self.n=n
        self.nbr=[0]*n
        self.star=[0]*n
        adj=[[] for v in range(n)]
        for j,(u,v) in enumerate(E):
            self.nbr[u]|=1<<v; self.nbr[v]|=1<<u
            self.star[u]|=1<<j; self.star[v]|=1<<j
            adj[u].append((v,j));adj[v].append((u,j))
        self.full=(1<<n)-1
        @lru_cache(None)
        def possible(live):
            if not live:return True
            i=(live&-live).bit_length()-1
            return any(possible(live^(1<<i)^(1<<v)) for v in ids(self.nbr[i]&live))
        self.possible=possible
        def pm(live):
            if not live:
                yield 0
                return
            i=(live&-live).bit_length()-1
            for v,j in adj[i]:
                if live>>v&1:
                    for Q in pm(live^(1<<i)^(1<<v)):
                        yield Q|(1<<j)
        self.A=list(pm(self.full))
        self.all=(1<<len(self.A))-1
        self.columns=[0]*len(E)
        for k,M in enumerate(self.A):
            for j in ids(M):self.columns[j]|=1<<k

    def connected(self,S):
        seen=z=S&-S
        while z:
            x=z&-z
            z-=x
            t=self.nbr[x.bit_length()-1]&S&~seen
            z|=t;seen|=t
        return seen==S

    def brick(self):
        for i,j in combinations(range(self.n),2):
            T=self.full^(1<<i)^(1<<j)
            if not self.connected(T) or not self.possible(T):return False
        return self.n>=4

    def singleton(self):
        piv={}
        def reduce(q,p):
            while q:
                i=(q&-q).bit_length()-1
                if i not in piv:break
                w,b=piv[i]
                q^=w;p^=b
            return q,p
        for j,x in enumerate(self.columns):
            q,p=reduce(x,1<<j)
            if q:piv[(q&-q).bit_length()-1]=q,p
        for k in range(len(self.A)):
            q,p=reduce(1<<k,0)
            if not q:
                assert all((size(z&p)%2)==(i==k) for i,z in enumerate(self.A))
                yield k,p

    def pins(self,k):
        if len(self.A)==1:return [()]
        edges=list(ids(self.A[k]))
        one=[(i,) for i in edges if self.columns[i]==1<<k]
        if one:return one
        return [(i,j) for i,j in combinations(edges,2)
                if self.columns[i]&self.columns[j]==1<<k]

    def tight_shores(self,zero):
        # All nontrivial odd cuts meeting each matching indexed by 'zero'
        # once: choose the unique crossing edge of any one such matching,
        # and sides of the OTHER pairs. One representative per complement.
        assert zero
        k=(zero&-zero).bit_length()-1
        m=list(ids(self.A[k]))
        @lru_cache(None)
        def cut(S):
            if not S:return 0
            z=S&-S
            return cut(S-z)^self.star[z.bit_length()-1]
        for j in m:
            a,b=self.E[j]
            v=[(1<<self.E[i][0])|(1<<self.E[i][1]) for i in m if i!=j]
            def split(h,S):
                if h==len(v):
                    if 1<size(S)<self.n-1:
                        C=cut(S)
                        if all(size(self.A[t]&C)==1 for t in ids(zero)):
                            yield S,C
                    return
                yield from split(h+1,S)
                yield from split(h+1,S|v[h])
            yield from split(0,1<<a)

    def min_support(self,k,h,tie_edge):
        if not (h>>k&1):return False
        for col in self.columns:
            if (col>>k)&1 and not(col&~h) and (col!=h or not tie_edge):return False
        for S,C in self.tight_shores(self.all^h):
            if size(C&self.A[k])!=3:continue
            a=[size(C&self.A[j]) for j in ids(h)]
            if max(a)<=3 and min(a)==1:return False
        return True


def audit(n,E,stats,dist=None,h=None,tie_edge=True,detail=False):
    g=Graph(n,E)
    stats['graphs']+=1
    if not g.A:return
    stats['matchings']+=len(g.A)
    b=g.brick()
    stats['brick']+=int(b)
    for k,p in g.singleton():
        pins=g.pins(k)
        if not pins:raise AssertionError(('counterexample',n,E,k,g.A[k],p))
        stats['pins'+str(len(pins[0]))]+=1
        if b and (dist is not None or h is not None):
            if dist is not None:h=g.columns[dist]
            if h>>k&1:
                if g.min_support(k,h,tie_edge):
                    stats['singleton_at_minimal_h']+=1
                    if detail:
                        print('witness',n,'|pm|',len(g.A),'M',list(ids(g.A[k])),
                              'p',list(ids(p)),'pins',pins,'support size',size(h))
    return g


def petersen_shore():
    # Replace vertex 0 by triangle 0,10,11, retaining the three boundary edges.
    E=[e for e in P if 0 not in e]+[(0,10),(10,11),(11,0),(0,1),(10,4),(11,5)]
    G=Graph(12,E)
    h=sum(1<<k for k,M in enumerate(G.A) if size(M>>15)==3)
    st=Counter()
    print('shore E',E)
    audit(12,E,st,h=h,tie_edge=False,detail=True)
    print('shore',dict(st))


def glued(kinds,ports=2,direct=(),twists=None):
    # K has hubs a,b. Each is expanded into a complete bipartite graph
    # B_{ports}, I_{ports-1}, with a distinguished e joining I to I.
    B=[list(range(ports)),list(range(ports,2*ports))]
    I=[list(range(2*ports,3*ports-1)),list(range(3*ports-1,4*ports-2))]
    E=[(I[0][0],I[1][0])]
    for s in [0,1]:
        E.extend(product(B[s],I[s]))
    E.extend((B[0][i],B[1][j]) for i,j in direct)
    n=4*ports-2
    for h,kind in enumerate(kinds):
        W=P if kind=='P' else list(combinations(range(4),2))
        for a,b in W:
            if a>=2:E.append((n+a-2,n+b-2))
        for a in [0,1]:
            neighbors=[j for i,j in W if i==a and j>=2]
            for q,v in enumerate(neighbors):
                places=(q,) if twists is None else twists[h][a][q]
                E.extend((B[a][t],n+v-2) for t in places)
        n+=8 if kind=='P' else 2
    return n,E


def expansion():
    # Delete e and contract one or two odd blocks; the remaining brick is P.
    for u,v in [(0,1),(0,2)]:
        for su,sv in [(1,0),(1,1)]:
            E=[]
            extra=10
            where={}
            for a,t in [(u,su),(v,sv)]:
                if not t:
                    where[a]=a
                    continue
                center=extra
                where[a]=center
                E.extend([(a,center),(center,extra+1)])
                extra+=2
            sides=[]
            for a,t in [(u,su),(v,sv)]:
                cuts=[i for i,e in enumerate(P) if a in e]
                sides.append([{},*[{j:where[a]+1} for j in cuts]] if t else [{}])
            st=Counter()
            for d,e in product(*sides):
                W=[(where[u],where[v])]+E+[(d.get(j,a) if a==u else e.get(j,a) if a==v else a,
                          d.get(j,b) if b==u else e.get(j,b) if b==v else b)
                         for j,(a,b) in enumerate(P)]
                audit(extra,W,st,dist=0)
            print('expanded Petersen',u,v,su,sv,dict(st))
    # Also a single block containing both endpoints. B=3 and I=2.
    E=[(10,11)]+list(product([0,12,13],[10,11]))
    E.extend((a,b) for a,b in P if a!=0)
    E.extend([(0,1),(12,4),(13,5)])
    st=Counter();audit(14,E,st,dist=0,detail=True)
    print('double expansion',dict(st))


def stress():
    rng=Random(151212)
    for kinds in ['KK','KP','PP','KKK','KKP']:
        st=Counter()
        direct=[(0,0),(1,1),(0,1),(1,0)]
        for z in range(90):
            opts=[(0,),(1,),(0,1)]
            twists=[[[rng.choice(opts),rng.choice(opts)] for side in range(2)] for h in kinds]
            if z==0:twists=None
            D=[e for e in direct if z and rng.randrange(5)==0]
            n,E=glued(kinds,2,D,twists)
            audit(n,E,st,dist=0)
        print('cut',kinds,dict(st),flush=True)
    for kinds in ['KK','KP','KKK']:
        st=Counter()
        for z in range(16):
            opts=[(0,),(1,),(2,),(0,1),(1,2),(0,2)]
            twists=[[[rng.choice(opts),rng.choice(opts)] for side in range(2)] for h in kinds]
            n,E=glued(kinds,3,[],twists)
            audit(n,E,st,dist=0)
        print('cut 3 ports',kinds,dict(st),flush=True)


def expanded_copies():
    # Split each positive vertex into two ports, with one interior vertex.
    # Keep both possible ports for some of its neighbors. If two positives
    # touch, take a nonempty subset of the four direct port pairs.
    rng=Random(2071572)
    for b in [1,2]:
        for both in [False,True]:
            st=Counter()
            def port(v):
                if v==0:return [0,10]
                if v==b and both:return [b,12]
                return [v]
            for _ in range(90):
                E=[(11,13 if both else b),(0,11),(10,11)]
                if both:E.extend([(b,13),(12,13)])
                for i,j in P:
                    choices=list(product(port(i),port(j)))
                    mask=rng.randrange(1,1<<len(choices))
                    E.extend(choices[t] for t in ids(mask))
                audit(14 if both else 12,E,st,dist=0)
            print('expanded copies',b,both,dict(st),flush=True)


def extra():
    G=Graph(10,P+[(0,2)])
    st=Counter()
    audit(10,G.E,st,dist=15,detail=True)
    print('negative pair',dict(st))
    # A branch example where e is NOT a minimal support. Distinguish
    # testing a local assertion from reaching that branch of the proof.
    T=[[(0,),(1,)],[(0,),(0,)]],[[(0,),(0,)],[(0,),(1,)]]
    n,E=glued('PK',2,[(1,1)],T)
    G=Graph(n,E)
    assert G.brick() and len(G.A)==18
    U=G.star[0]^G.star[14]^G.star[15]
    tau=[size(U&M) for M in G.A]
    assert set(tau)=={1,3}
    s=sum(1<<j for j,t in enumerate(tau) if t==3)
    h=G.columns[0]
    assert size(s)==2 and size(h)==8 and s&~h==0
    for k,p in G.singleton():
        assert s>>k&1 and not G.min_support(k,h,True)
        print('nonminimal example',k,list(ids(G.A[k])),list(ids(p)),G.pins(k))
    print('nonminimal E',E)


if __name__=='__main__':
    petersen_shore()
    expansion()
    stress()
    expanded_copies()
    extra()
