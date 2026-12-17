"""Exact test of parity projection, nested choices, path ends, and both steps."""
from ultra_check_44_table import Instance, Counter, mask, bits, union, combinations, cases, expand,petersen
from functools import lru_cache

def lam(s,t):return (s&t) in (0,s,t)
@lru_cache(None)
def families(Q):
    N={s:{t for t in Q if t!=s and lam(s,t)} for s in Q}
    def rec(chosen,free,old):
        if not free and not old:
            yield frozenset(chosen)
            return
        u=max(free|old,key=lambda s:len(N[s]&free))
        for v in sorted(free-N[u]):
            yield from rec(chosen+[v],N[v]&free,N[v]&old)
            free.remove(v);old.add(v)
    return tuple(rec([],set(Q),set()))

def sub(E,i):
    n=1+max(map(max,E));x,y=E[i]
    return E[:i]+[(x,n)]+E[i+1:]+[(n,n+1),(n+1,y)]

class Block:
    def __init__(self,I,P):
        self.parts=P
        self.degs=[0]*len(P)
        adj=[set() for _ in P]
        for i,t in enumerate(P):
            for x in bits(t):self.degs[i]^=I.D[x]
        for i,j in combinations(range(len(P)),2):
            if self.degs[i]&self.degs[j]:
                adj[i].add(j);adj[j].add(i)
        color={0:0}
        front=[0]
        while front:
            u=front.pop()
            for v in adj[u]:
                if v not in color:
                    color[v]=1-color[u]
                    front.append(v)
        assert len(color)==len(P)
        self.nonbip=any(color[u]==color[v] for u in color for v in adj[u])
        self.pet=len(P)==10 and all(len(Y)==3 for Y in adj) and all(len(adj[i]&adj[j])==int(j not in adj[i]) for i,j in combinations(range(10),2))
        self.cuts=set()
        if self.pet:
            for Z in combinations(range(1,10),5):
                if all(len(adj[i]&set(Z))==2 for i in Z):
                    self.cuts.add(self.local(mask(Z)))
            assert len(self.cuts)==6
        self.inc={t if not t&1 else ((1<<I.n)-1)^t:t for t in P if t.bit_count()>1}
    def local(self,S):
        v=0
        for i in bits(S): v^=self.degs[i]
        return v
    def project(self,S):
        return self.local(mask(i for i,t in enumerate(self.parts) if (t&S).bit_count()%2))

def blocks(I,L):
    U=(1<<I.n)-1
    par={s:min((t for t in L|{U} if s!=t and s&t==s),key=int.bit_count) for s in L}
    for t in L|{U}:
        ch=[s for s in L if par[s]==t]
        parts=ch+[1<<x for x in bits(t^union(ch))]+([U^t] if t!=U else [])
        yield Block(I,parts)

def count_edges(V):
    return Counter(i for v in V for i in bits(v))
def audit(I,R):
    P,Q,cover=I.P,I.Q,I.cover
    fam={F:families(Q[F]) for F in I.faces}
    def below(F,G):return [H for H in cover[F] if H<=G]
    B={L:list(blocks(I,L)) for F in I.faces for L in fam[F]}
    for A in I.faces:
        for L in fam[A]:
            for S in I.sh:
                if not any(F<=A and S in Q[F] for F in I.faces):continue
                # Stronger than checking (1) on matchings. Check each edge ID.
                assert count_edges([I.sh[S]]+[I.sh[t] for t in L])==count_edges(K.project(S) for K in B[L])
                if S in Q[A]:
                    assert all(K.project(S) in K.degs for K in B[L])
                R['identity']+=1
        for G in I.above[A]:
            for LG in fam[G]:
                LL=[L for L in fam[A] if LG<=L]
                assert LL
                for L in LL:
                    R['nested']+=1
                    assert (L&Q[G])==LG
                    for K in B[L]:
                        if not K.nonbip or not (K.inc.keys()-LG):continue
                        ends=[H for H in below(A,G) if len(K.inc.keys()-Q[H])==1]
                        assert ends
                        R['nonbip_end']+=1
                        if not K.pet:continue
                        R['pet_end']+=1
                        for H in ends:
                            assert I.jump[A,H]==1
                            D=Q[A]-Q[H]
                            anchor=K.inc[next(iter(K.inc.keys()-Q[H]))]
                            fixed=union(I.D[x] for x in bits(anchor))
                            rows=[M for M in H if all(I.s(M,S)==1 for S in D)]
                            for M in rows:
                                for C in K.cuts:
                                    wanted=(M&C).bit_count()
                                    assert wanted in (1,3)
                                    assert any(not ((N^M)&fixed) and (N&C).bit_count()==4-wanted for N in rows)
                                    R['flips']+=1
    for (F,H),j in I.jump.items():
        if j!=2:continue
        D=Q[F]-Q[H]
        for M in P:
            if not all(I.s(M,S)>0 for S in D):continue
            G=min((U for U in I.faces if F<=U and M in U),key=len)
            assert H<=G
            for LG in fam[G]:
                for L in fam[H]:
                    if not LG<=L:continue
                    active=[K for K in B[L] if K.project(next(iter(D))) not in K.degs]
                    assert len(active)==1
                    K=active[0]
                    assert K.pet and len({K.project(S) for S in D})==1
                    if not (K.inc.keys()-LG):
                        R['intact']+=1
                        assert all(I.s(M,S)>=2 for S in D)
                        R['over_two']+=int(any(I.s(M,S)>2 for S in D))
                        # A lifted C* must vanish on every other F-cover in G.
                        facecut=[S for S in D if I.sh[S] in K.cuts]
                        assert len(facecut)==1 and I.s(M,facecut[0])==2
                        assert all(facecut[0] in Q[U] for U in below(F,G) if U!=H)
                        continue
                    for Hp in below(H,G):
                        if len(K.inc.keys()-Q[Hp])!=1:continue
                        Bdiff=Q[H]-Q[Hp]
                        R['inner']+=1
                        R['max_simultaneous']=max(R['max_simultaneous'],len(D)*len(Bdiff))
                        for j in (0,1):
                            ns=[N for N in Hp if all(I.s(N,S)==j for S in D)
                                and all(I.s(N,S)==1 for S in Bdiff)]
                            assert ns
                            assert all(all(I.s(N,S)<=I.s(M,S) for S in Q[F]) for N in ns)
                            R['all_choices']+=len(ns)*len(D)*len(Bdiff)

def unadapted():
    return [(10 if x==1 else x,10 if y==1 else y) for x,y in petersen()[1:]]+[(0,11),(0,12),(11,12),(10,1),(10,13),(1,13),(0,10),(11,1),(12,13)]

def main():
    R=Counter();r=Counter()
    P=expand(petersen(),0)
    E=[unadapted(),sub(P,0),sub(sub(P,0),10),sub(sub(P,0),4),sub(sub(sub(P,0),10),4)]
    for G in list(cases())+E:
        I=Instance(G)
        audit(I,R)
        I.test(r)
        print(I.n,len(I.faces),len(I.Q[frozenset(I.P)]),max(len(families(A)) for A in I.Q.values()),flush=True)
    print('geometry',dict(R))
    print('table',dict(r))
if __name__=='__main__':main()
