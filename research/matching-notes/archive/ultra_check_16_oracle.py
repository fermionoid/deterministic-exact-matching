"""Cost supports, moving triples and signed sums from edge sets. Run with -B."""
from collections import Counter
from itertools import combinations, permutations
from functools import lru_cache
from fractions import Fraction
from random import Random
from hole_pencil import Pencil


def trim(p):
    p=list(p)
    while p and not p[-1]:
        p.pop()
    return p


def gcdpoly(a,b):
    a,b=trim(a),trim(b)
    while b:
        while len(a)>=len(b):
            r=Fraction(a[-1],b[-1])
            for i,x in enumerate(reversed(b)):
                a[-i-1]-=x*r
            a=trim(a)
        a,b=b,a
    return [Fraction(x,a[-1]) for x in a] if a else []


def common(P):
    g=[]
    for row in P:
        g=gcdpoly(g,row)
    return g


def simple(g):
    return bool(g[0] and g[-1] and len(gcdpoly(g,[j*g[j] for j in range(1,len(g))]))==1)


def qrank(A):
    A=[list(map(Fraction,r)) for r in A]
    k=0
    for c in range(len(A[0]) if A else 0):
        j=next((i for i in range(k,len(A)) if A[i][c]),None)
        if j is None:
            continue
        A[k],A[j]=A[j],A[k]
        for i in range(k+1,len(A)):
            if A[i][c]:
                r=A[i][c]/A[k][c]
                A[i]=[x-r*y for x,y in zip(A[i],A[k])]
        k+=1
    return k


class Oracle:
    def __init__(self,n,E):
        self.n,self.E=n,list(E)
        self.V=set(range(n))
        self.pairs=[tuple(sorted((a,b))) for a,b,w in E]
        self.adj=[[] for _ in self.V]
        self.blue=[[] for _ in self.V]
        for i,(u,v,c) in enumerate(E):
            self.adj[u].append((i,v))
            self.adj[v].append((i,u))
            if not c:
                self.blue[u].append((i,v))
                self.blue[v].append((i,u))

        @lru_cache(None)
        def rec(mask):
            if not mask:
                return [()]
            x=mask&-mask
            todo=mask^x
            return [(i,)+M for i,v in self.adj[x.bit_length()-1] if (1<<v)&todo
                    for M in rec(todo^(1<<v))]

        self.match=[rec(((1<<n)-1)^(1<<v)) for v in range(n)]
        self.D={v for v in self.V if self.match[v]}
        self.ok=bool(self.D) and self.D|{w for v in self.D for _,w in self.adj[v]}==self.V
        self.level=[0]*(1+n//2)
        self.step=[0]*(1+n//2)
        self.costs=[set() for _ in self.V]
        self.terms=[]
        for v,Ms in enumerate(self.match):
            for M in Ms:
                t=sum(E[i][2] for i in M)
                self.costs[v].add(t)
                self.level[t]|=1<<v
                red={a for i in M if E[i][2] for a in self.pairs[i]}
                enter=[(i,j) for i,j in self.blue[v] if j in red]
                for i,j in enter:
                    self.step[t]|=1<<j
                edges=[self.pairs[i] for i in M]
                crosses=sum(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(edges,2))
                self.terms.append((v,t,M,(-1)**(v+crosses),enter))
        if self.D:
            self.a=min(min(s) for s in self.costs if s)
            self.b=max(max(s) for s in self.costs if s)
            self.L=self.b-self.a
            self.columns=self.level[self.a:self.b+1]+self.step[self.a+1:self.b+1]

    def hall(self,all_losses=False):
        # Direct Hall inequalities. When requested, count lost events for each F.
        union=[0]
        for S in self.columns:
            offset=len(union)
            for i in range(offset):
                X=union[i]|S
                if bin(X).count('1') < bin(i+offset).count('1'):
                    return False
                union.append(X)
        if all_losses:
            for F in range(1<<self.n):
                assert sum((X & ~F)==0 for X in self.columns)<=bin(F).count('1')
        return True

    def coefficients(self,x):
        rows=[[0]*(2*self.L+1) for _ in self.V]
        for v,t,M,sign,enter in self.terms:
            val=sign
            for e in M:
                val*=x[e]
            i=t-self.a
            rows[v][i]+=val
            for e,j in enter:
                assert 1<=i<=self.L
                rows[j][self.L+i]+=(1 if j<v else -1)*val*x[e]
        return rows

    def matching(self,M,t):
        used=set()
        w=0
        for i in M:
            assert type(i) is int and 0<=i<len(self.E)
            a,b,c=self.E[i]
            assert a not in used and b not in used
            used.update([a,b])
            w+=c
        assert w==t and len(used)==self.n-1
        return next(iter(self.V-used))

    def result(self,ans):
        holes,steps=ans
        assert set(holes)==set(range(self.a,self.b+1))
        assert set(steps)==set(range(self.a+1,self.b+1))
        used=[]
        for t,(h,M) in holes.items():
            assert self.matching(M,t)==h
            used.append(h)
        for t,(j,A,B) in steps.items():
            v=self.matching(A,t)
            w=self.matching(B,t-1)
            assert len(A-B)==len(B-A)==1 and len({j,v,w})==3
            f,e=next(iter(A-B)),next(iter(B-A))
            assert set(self.pairs[f])=={j,w} and set(self.pairs[e])=={j,v}
            assert self.E[f][2]==1 and self.E[e][2]==0
            used.append(j)
        assert len(set(used))==len(used)


class Inspect(Pencil):
    def specialize(self):
        self.final=super().specialize()
        return self.final


def run(src,stats,deep=False):
    if not src.ok:
        try:
            Pencil(src.n,src.E)
        except ValueError:
            stats['invalid']+=1
            return
        raise AssertionError(('admission',src.E))
    assert src.hall(all_losses=src.n<=5),src.E
    s=Inspect(src.n,src.E)
    assert set(s.D)==src.D and (s.a,s.b)==(src.a,src.b)
    assert all((s.lo[v],s.hi[v])==(min(src.costs[v]),max(src.costs[v])) for v in src.D)
    ans=s.solve()
    src.result(ans)
    x,P=s.final
    C=src.coefficients(x)
    assert [r[:src.L+1] for r in C]==P and C==s.combined(x,P),(x,C,P,src.E)
    for v in src.D:
        assert simple(P[v][s.lo[v]-s.a:s.hi[v]-s.a+1])
    assert len(common(P))==1
    if deep:
        assert qrank(C)==2*src.L+1
    for col,S in enumerate(src.columns):
        numeric=sum(1<<v for v,r in enumerate(C) if r[col])
        assert numeric and not numeric & ~S
        if S!=numeric:
            stats['support_lost_level' if col<=src.L else 'support_lost_center']+=1
    stats.update(s.count)
    stats['valid']+=1
    stats['nonzero_defect']+=int(s.count['initial_defect']>0)
    stats['max_defect']=max(stats['max_defect'],s.count['initial_defect'])
    stats['witnesses']+=2*src.L+1
    stats['fully_saturated']+=int(src.L==src.n//2)
    stats['nonzero_a']+=int(s.a>0)


def orbits(n):
    pairs=list(combinations(range(n),2))
    positions={e:i for i,e in enumerate(pairs)}
    maps=[[2*positions[tuple(sorted((p[u],p[v])))] for u,v in pairs] for p in permutations(range(n))]
    seen=bytearray(1<<(2*len(pairs)))
    for w,found in enumerate(seen):
        if found:
            continue
        cells=[(w>>(2*i))&3 for i in range(len(pairs))]
        count=0
        for perm in maps:
            number=sum(c<<j for c,j in zip(cells,perm))
            if not seen[number]:
                seen[number]=1
                count+=1
        E=[(u,v,c) for state,(u,v) in zip(cells,pairs) for c in [0,1] if state & (1<<c)]
        yield E,count
    assert all(seen)


def small():
    for n in (1,3,5):
        stats=Counter()
        for E,count in orbits(n):
            src=Oracle(n,E)
            run(src,stats,deep=True)
            stats['labelled']+=count
            if src.ok:
                stats['valid_labelled']+=count
        print('orbits',n,dict(sorted(stats.items())),flush=True)


def random_graphs():
    rng=Random(16122026)
    stats=Counter()
    for _ in range(750):
        n=rng.choice([7,9,11,13])
        path=list(range(n))
        rng.shuffle(path)
        E=[(u,v,rng.randrange(2)) for u,v in zip(path,path[1:])]
        for a,b in combinations(path,2):
            if rng.random()<.17:
                E.append((a,b,rng.randrange(2)))
        for u,v,c in list(E):
            if rng.random()<.15:
                E.append((v,u,rng.randrange(2)))
        rng.shuffle(E)
        src=Oracle(n,E)
        assert src.ok
        run(src,stats,deep=True)
    print('random',dict(sorted(stats.items())),flush=True)


if __name__=='__main__':
    small()
    random_graphs()
