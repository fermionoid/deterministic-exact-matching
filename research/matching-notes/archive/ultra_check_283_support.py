"""Review 283. Exact generic rank from minors, not numerical substitutions.
Run with Python 3.11 or later. No imports from the manuscript.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product

def bits(S):
    while S:
        i=S&-S
        yield i
        S-=i

def subsets(S):
    T=S
    while True:
        yield T
        if not T: return
        T=(T-1)&S

def matchings(S):
    if not S:
        yield ()
        return
    i=S&-S
    for j in bits(S^i):
        for R in matchings(S^i^j):
            yield (i|j,)+R

def covers(n,d):
    # n <= 8. Nontrivial odd cuts need only be checked for triples.
    V=(1<<n)-1
    M=tuple(matchings(V))
    odd=[sum(Z) for Z in combinations(bits(V),3)]
    fail=[sum(1<<a for a,Z in enumerate(odd) if any(e&Z==e for e in T)) for T in M]
    present=[sum(1<<j for j,e in enumerate(M[0]) if e in T) for T in M]
    seen=set()
    for I in combinations_with_replacement(range(len(M)),d):
        ok=0
        bad=(1<<len(odd))-1
        for i in I:
            ok|=present[i]
            bad&=fail[i]
        if ok!=((1<<(n//2))-1) or bad:continue
        edge=tuple(sorted(e for i in I for e in M[i]))
        if edge not in seen:
            seen.add(edge)
            yield edge

def audit(n,d,edge,cnt,only=None):
    V=(1<<n)-1
    mates=[3<<(2*i) for i in range(n//2)] if only is None else only[2]
    assert set(mates)<=set(edge)
    adj={i:0 for i in bits(V)}
    for e in edge:
        i,j=bits(e)
        adj[i]|=j
        adj[j]|=i

    @lru_cache(None)
    def nbr(S):
        if not S:return 0
        i=S&-S
        return adj[i]|nbr(S^i)

    def comps(N):
        while N:
            C=N&-N
            while (T:=C|(N&nbr(C)))!=C:
                C=T
            yield C
            N^=C

    @lru_cache(None)
    def cut(S):
        return sum(bool(S&e) and S&e!=e for e in edge)

    @lru_cache(None)
    def good(R,T):
        # True iff the generic minor K[R,T] is nonsingular.
        # A row outside T uses variables absent from all other rows of this minor.
        if not R:return True
        if R==T:
            i=R&-R
            return any(good(R^i^j,R^i^j) for j in bits(adj[i]&R))
        i=(R&~T)&-(R&~T)
        return any(good(R^i,T^j) for j in bits(adj[i]&T))

    @lru_cache(None)
    def bases(U,X):
        return tuple((U|X)^J for J in subsets(U|X)
                     if J.bit_count()==U.bit_count() and good(U,J))

    def support(U,X):
        N=0
        for B in bases(U,X): N|=B
        return N

    def rk(U,X,I):
        return max((I&B).bit_count() for B in bases(U,X))

    for pattern in (product(range(5),repeat=len(mates)) if only is None else [()]):
        U=X=0
        for v,e in zip(pattern,mates):
            if v==0: U|=e
            if v==1: X|=e
            if v==2: X|=e&-e
            if v==3: X|=e-(e&-e)
        if only is not None: U,X=only[:2]
        P=V^(U|X)
        N=support(U,X)
        C=0
        odd=0
        for J in comps(N):
            if J&X:C|=J
            else:
                assert J.bit_count()%2 and rk(U,X,J)==1
                odd+=1
        Z=nbr(N)&U&~N
        assert odd==Z.bit_count()
        assert all(not (e&U and e&C) or e&C==e for e in mates)
        assert support(U&C,X)==C
        assert cut(C)<=d*P.bit_count()
        assert rk(U,X,V^C)<=cut(C)
        cnt["deletions"]+=1
        if N!=C:cnt["nonzero_outside"]+=1
        if cut(C)>0 and cut(C)==d*P.bit_count():cnt["tight_charge"]+=1
        if not P:
            Aopts=[e for e in mates if e&U]
            for vals in product([0,1], repeat=len(Aopts)):
                A=sum(e for take,e in zip(vals,Aopts) if take)
                r=rk(U,X,A)
                h=max(sum(1 for e in Aopts if B&A&e==e) for B in bases(U,X))
                assert r<=2+(32+12*d)*h
                if not h: assert not r
                cnt["rank_instances"]+=1
                if r>2*h:cnt["rank_excess"]+=1
        if X.bit_count()<3:continue
        lines={}
        Uc=U&C
        for e in mates:
            if e&Uc!=e or rk(Uc,X,e)==2:continue
            i=e&-e
            S=sum(v for v in bits(C) if rk(Uc,X,i|v)==1)
            assert not (nbr(e)&C&~S)
            if S in lines:continue
            b=(S&X).bit_count()
            assert b<=1
            Z=nbr(C^S)&Uc&S
            assert Z==sum(f&S for f in mates if f&Uc and f&S and f&~S)
            Jlist=[J for J in comps(C^S) if not J&X]
            assert Z.bit_count()==len(Jlist)+1-b
            for J in Jlist:
                assert J.bit_count()%2 and rk(Uc,X,J|S)==2
            Q=S|sum(Jlist)
            assert Q.bit_count()%2 and Q.bit_count()>=3 and (V^Q).bit_count()>=2
            assert nbr(Q)&~C
            lines[S]=Q
            cnt["shores"]+=1
            if Jlist: cnt["shore_with_extra"]+=1
        for v in bits(C):
            T=0
            for S,Q in lines.items():
                if v&Q:T|=S
            if T:
                dim=rk(Uc,X,T)
                assert dim<=2
                if dim==2:cnt['two_lines']+=1
        assert rk(Uc,X,sum(lines))<=2*cut(C)
        if only is not None:return C,lines

if __name__=='__main__':
    for n,d in [(6,3),(6,4),(8,3)]:
        cnt=Counter()
        for edge in covers(n,d):
            audit(n,d,edge,cnt)
            cnt["graphs"]+=1
        print(n,d,dict(cnt))


def mask(*ids):
    return sum(1<<i for i in ids)

def two_shores():
    edges=[(0,3),(3,4),(4,1),(0,5),(5,6),(6,0),(1,7),(7,8),(8,1)]
    family=[[mask(i,9+(i+j)%9) for i in range(9)] for j in range(9)]
    for i,j in edges:
        family.append([mask(i,j),mask(i+9,j+9)]+[mask(h,h+9) for h in range(9) if h not in (i,j)])
    assert len(family)==18 and all(len(t)==9 and sum(t)==2**18-1 for t in family)
    # Crossing matchings alone form K_9,9, strictly above 9 on all nontrivial odd cuts.
    for a,b in product(range(10),repeat=2):
        if (a+b)%2 and 3<=a+b<=15:assert 9*(a+b)-2*a*b>9
    m=[mask(i,9+i) for i in range(3)]
    for i,j in [(3,4),(5,6),(7,8)]:
        m.extend([mask(i,j),mask(9+i,9+j)])
    edge=sum(family,[])
    cnt=Counter()
    C,shores=audit(18,18,edge,cnt,(mask(*range(3,9)),mask(0,1,2),m))
    assert C==511
    assert shores=={mask(0,4,5,6):mask(0,3,4,5,6),mask(1,3,7,8):mask(1,3,4,7,8)}
    print('two-shore example',cnt,shores)

if __name__=='__main__':
    two_shores()

