"""Constructive local algorithm of robust_integer.md. Vertices 0..2n-1.

Result[0] is YES, NO or UNKNOWN. The last records an unmet local condition.
Parallel edges retain their indices. Only exact integer operations are used.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
from operator import index
import networkx as nx


class Obstruction(Exception):
    pass


def small_match(edges, values, target, d):
    """Find a matching of at most d-1 edges with specified sum modulo d."""
    target %= d
    if target == 0:
        return ()
    pool = [e for e, z in sorted(values.items()) if z % d]
    # Cheap special cases do not change the worst-case bound.
    for e in pool:
        if values[e] % d == target:
            return (e,)
    if d == 2:
        return None

    def exists(allowed, j):
        b = 2*j
        full = (1 << b)-1

        @lru_cache(None)
        def wedge(e, mask):
            # v_u wedge v_v added at the right of the current exterior blade.
            u, v = edges[e][:2]
            u, v = u+1, v+1
            z = []
            for k in range(b):
                if mask >> k & 1:
                    continue
                for h in range(k+1,b):
                    if mask >> h & 1:
                        continue
                    c = u**k*v**h-u**h*v**k
                    if (bin(mask >> k).count("1")+bin(mask >> h).count("1")) % 2:
                        c = -c
                    z.append((mask | (1 << k) | (1 << h), c))
            return z

        dp = [defaultdict(int) for k in range(j+1)]
        dp[0][0,0,0] = 1
        for e in allowed:
            for k in reversed(range(j)):
                for (t, a, b0), v in dp[k].items():
                    if not v:
                        continue
                    z = (t+values[e]) % d
                    if k+1 == j and z != target:
                        continue
                    for aa, ca in wedge(e,a):
                        for bb, cb in wedge(e,b0):
                            dp[k+1][z,aa,bb] += ca*cb*v
        found = dp[j].get((target,full,full),0)
        assert found>=0
        wedge.cache_clear()
        return bool(found)

    for j in range(2,min(d,len(pool)+1)):
        if not exists(pool,j):
            continue
        current=pool[:]
        for e in pool:
            if len(current)==j:
                break
            test=[g for g in current if g!=e]
            if exists(test,j):
                current=test
        assert len(current)==j
        assert len({v for e in current for v in edges[e][:2]})==2*j
        assert sum(values[e] for e in current)%d==target
        return tuple(current)
    return None


class Instance:
    def __init__(self, n, edges):
        n=index(n)
        if n<0:raise ValueError("negative order")
        self.n=n
        self.V=frozenset(range(2*n))
        self.E=tuple(tuple(map(index,e)) for e in edges)
        self.inc=[[] for v in self.V]
        for e,(u,v,w) in enumerate(self.E):
            if u==v or u not in self.V or v not in self.V or w not in (0,1):
                raise ValueError("requires loopless, bit-colored edges")
            self.inc[u].append(e)
            self.inc[v].append(e)
        self.stats=Counter()
        self.trace=[]

    def mate(self,e,v):
        u,z,_=self.E[e]
        assert v in (u,z)
        return u+z-v

    def weight(self,M):
        return sum(self.E[e][2] for e in M)

    def covered(self,M):
        return {v for e in M for v in self.E[e][:2]}

    def verify(self,M):
        return len(M)==self.n and self.covered(M)==self.V

    def ordinary(self,vertices,score):
        self.stats['ordinary']+=1
        g=nx.Graph()
        g.add_nodes_from(sorted(vertices))
        for e,(u,v,w) in enumerate(self.E):
            if u not in vertices or v not in vertices:
                continue
            value=score(e)
            if not g.has_edge(u,v) or value>g[u][v]['weight']:
                g.add_edge(u,v,weight=value,id=e)
        m=nx.max_weight_matching(g,maxcardinality=True)
        if len(m)*2!=len(vertices):
            return None
        return frozenset(g[u][v]['id'] for u,v in m)

    def ref(self,X):
        assert self.verify(X)
        self.X=frozenset(X)
        self.J=[None]*len(self.V)
        self.pos=[None]*len(self.V)
        for e in X:
            u,v,_=self.E[e]
            self.J[u]=v
            self.J[v]=u
            self.pos[u]=self.pos[v]=e

    # A state walk is a tuple of (state before step, physical edge id).
    def head(self,u,e):
        return self.J[self.mate(e,u)]

    def gain(self,walk):
        return sum(self.E[e][2]-self.E[self.pos[u]][2] for u,e in walk)

    def sites(self,walk):
        return {self.pos[u] for u,e in walk}

    def cycle(self,walk,D):
        assert walk and len(walk)<=self.s and len(walk)==len(self.sites(walk))
        assert self.sites(walk).isdisjoint(D)
        for k,(u,e) in enumerate(walk):
            assert e not in self.X and self.head(u,e)==walk[(k+1)%len(walk)][0]
        return walk

    def flip(self,walks):
        minus,plus=set(),set()
        for walk in walks:
            self.cycle(walk,minus)
            minus.update(self.sites(walk))
            plus.update(e for u,e in walk)
        result=(self.X-minus)|plus
        assert self.verify(result) and self.weight(result)-self.weight(self.X)==sum(map(self.gain,walks))
        return result

    def path(self,u,z,D):
        self.stats['paths']+=1
        assert self.pos[u]!=self.pos[z] and not {self.pos[u],self.pos[z]}.intersection(D)
        for e in self.inc[u]:
            if self.head(u,e)==z:
                return ((u,e),)
        if self.L>=2:
            targets={self.mate(e,self.J[z]): e for e in self.inc[self.J[z]]}
            for e in self.inc[u]:
                w=self.head(u,e)
                if self.pos[w] not in D and self.pos[w] not in (self.pos[u],self.pos[z]) and w in targets:
                    return ((u,e),(w,targets[w]))
        removed=self.covered(D) | {self.J[u],z}
        Y=self.ordinary(self.V-removed,lambda e:int(e in self.X))
        if Y is None or len(Y-self.X)>self.L:
            raise Obstruction(('path',self.X,frozenset(D),u,z,self.L))
        at={v:e for e in Y for v in self.E[e][:2]}
        walk=[]
        while u!=z:
            e=at[u]
            walk.append((u,e))
            u=self.head(u,e)
            assert len(walk)<=self.L
        assert len(walk)==len(Y-self.X)
        return tuple(walk)

    def sign(self,Z,D,sig):
        at={v:e for e in Z for v in self.E[e][:2]}
        for root in sorted(self.V):
            u=root
            segment=[]
            total=0
            for _ in range(self.K):
                e=at[u]
                z=self.head(u,e)
                if self.pos[u] in D or self.pos[z] in D or e in self.X:
                    break
                segment.append((u,e))
                total+=sig*(self.E[e][2]-self.E[self.pos[u]][2])
                if z==root:
                    if total>0:
                        return self.cycle(tuple(segment),D)
                    break
                if total>self.L:
                    back=self.path(z,root,D | (self.sites(segment)-{self.pos[root]}))
                    closed=tuple(segment)+back
                    assert sig*self.gain(closed)>0
                    return self.cycle(closed,D)
                u=z
        raise Obstruction(('segment',self.X,frozenset(D),Z,self.K,self.L))

    def phase(self,D,d):
        """A real nonzero cycle or a valid potential certificate on the core."""
        self.stats['phase_queries']+=1
        if D==self.X:
            raise Obstruction(('no root',self.X))
        r=min(self.X-D)
        o=self.E[r][0]
        F=self.covered(D|{r})
        core=self.V-F
        paths={v:self.path(o,v,D) for v in sorted(core)}
        H={v:self.gain(p)%d for v,p in paths.items()}
        for i in sorted(core):
            for e in self.inc[i]:
                j=self.head(i,e)
                if j not in core:
                    continue
                g=self.E[e][2]-self.E[self.pos[i]][2]
                if (H[i]+g-H[j])%d==0:
                    continue
                if i==j:
                    return self.cycle(((i,e),),D),None
                ip=self.path(o,i,D|{self.pos[j]})
                qi=self.path(i,o,D | ((self.sites(ip)|self.sites(paths[i]))-{r}))
                qj=self.path(j,o,D | ((self.sites(ip)|self.sites(paths[j])|{self.pos[i]})-{r}))
                for walk in (paths[i]+qi,ip+qi,paths[j]+qj,ip+((i,e),)+qj):
                    if self.gain(walk)%d:
                        return self.cycle(walk,D),None
                raise AssertionError("four zero switches imply the prescribed difference")
        p={v:H[self.J[v]] for v in core}
        constants={(self.E[self.pos[v]][2]-H[v]-H[self.J[v]])%d for v in core}
        if len(constants)>1:
            raise Obstruction(('offsets',self.X,frozenset(D|{r})))
        c=next(iter(constants),0)
        assert all((w-p[u]-p[v]-c)%d==0 for u,v,w in self.E if u in core and v in core)
        return None,(F,p,c)

    def residue(self,F,p,c,d,r):
        """Rebuild a perfect matching of the new residue, or give the necessary rejection."""
        self.stats['residue_queries']+=1
        p=p.copy()
        defaults={}
        for u in sorted(F):
            choices=defaultdict(dict)
            for e in self.inc[u]:
                v=self.mate(e,u)
                if v not in F:
                    choices[(self.E[e][2]-p[v]-c)%d][v]=e
            if not choices:
                raise Obstruction(('no default',u,F))
            p[u]=max(choices,key=lambda a:len(choices[a]))
            defaults[u]=choices[p[u]]
        values={e:(w-p[u]-p[v]-c)%d for e,(u,v,w) in enumerate(self.E)}
        assert all(not t or F.intersection(self.E[e][:2]) for e,t in values.items())
        target=(r-sum(p.values())-self.n*c)%d
        q=small_match(self.E,values,target,d)
        if q is None:
            return None,(d,F,p,c,target)
        fixed=list(q)
        used=self.covered(fixed)
        for u in sorted(F-used):
            e=next((e for v,e in defaults[u].items() if v not in used),None)
            if e is None:
                raise Obstruction(('default reuse',u,F))
            assert values[e]==0
            fixed.append(e)
            used.update(self.E[e][:2])
        done=set()
        for e in fixed:
            u,v,_=self.E[e]
            if e not in self.X:
                if self.J[u]==v:
                    cyc=((u,e),)
                else:
                    cyc=((u,e),)+self.path(self.J[v],u,done)
                self.ref(self.flip([cyc]))
                self.stats['forced']+=1
            done.add(e)
            assert done<=self.X
        assert self.weight(self.X)%d==r%d
        return self.X,None

    def solve(self,r,L,K,d_limit=None):
        """d_limit caps the exponential residue search, not the local phase test."""
        r,L,K=map(index,(r,L,K))
        if d_limit is not None:d_limit=index(d_limit)
        self.L,self.K,self.s=L,K,L+K
        if not 1<=L<K:
            raise ValueError('require 1<=L<K')
        self.stats.clear()
        self.trace=[]
        A=self.ordinary(self.V,lambda e:-self.E[e][2])
        if A is None:return 'NO',('no perfect matching',)
        Z=self.ordinary(self.V,lambda e:self.E[e][2])
        if r<self.weight(A) or r>self.weight(Z):return 'NO',('range',self.weight(A),self.weight(Z))
        if r in (self.weight(A),self.weight(Z)):return 'YES',A if r==self.weight(A) else Z
        self.ref(A)
        F,d=set(),1
        try:
            while True:
                blocked={self.pos[v] for v in F}
                self.trace.append((d,len(F),self.weight(self.X)))
                t=r-self.weight(self.X)
                while abs(t)>self.s:
                    move=self.sign(Z if t>0 else A,blocked,1 if t>0 else -1)
                    self.ref(self.flip([move]))
                    self.stats['toward']+=1
                    old=t
                    t=r-self.weight(self.X)
                    assert t%d==0 and abs(t)<abs(old)
                if not t:return 'YES',self.X
                sums={0:()}
                taken=[]
                while True:
                    if t in sums:
                        answer=self.flip([taken[i] for i in sums[t]])
                        assert self.weight(answer)==r
                        return 'YES',answer
                    R={v for v in sums if abs(v)<=self.s}
                    move=None
                    posneg=[]
                    for other,sig in ((Z,1),(A,-1)):
                        candidate=self.sign(other,blocked,sig)
                        a=self.gain(candidate)
                        if any(abs(q+a)<=self.s and q+a not in R for q in R):
                            move=candidate
                            break
                        posneg.append(abs(a))
                    if move is None:
                        g=gcd(*posneg)
                        residues={v%g for v in R}
                        e=next(i for i in range(1,g+1) if all((q+i)%g in residues for q in residues))
                        assert e>=2*d and e%d==0 and t%e!=0
                        move,cert=self.phase(blocked,e)
                        if move is None:
                            if d_limit is not None and e>d_limit:
                                raise Obstruction(('modulus',e))
                            F,p,c=cert
                            d=e
                            assert len(F)<=5*self.s*self.s*(d-1)
                            new,bad=self.residue(F,p,c,d,r)
                            if new is None:return 'NO',bad
                            break
                    h=self.gain(move)
                    assert any(abs(q+h)<=self.s and q+h not in R for q in R)
                    sums.update({v+h:idx+(len(taken),) for v,idx in sums.items()})
                    taken.append(move)
                    blocked.update(self.sites(move))
                    self.stats['reserve']+=1
                    assert len(taken)<=2*self.s
        except Obstruction as exc:
            return 'UNKNOWN',exc.args[0]
