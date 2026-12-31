"""Enumerate regular multigraphs with distinguished M,f, modulo relabeling pairs.
Each bottom edge and each edge of M has a separate number.
"""
from itertools import combinations_with_replacement,permutations,product
from functools import lru_cache
from collections import Counter

def bits(v):
    while v:
        q=v&-v
        yield q.bit_length()-1
        v-=q


def regular(n,k):
    def step(i,d,prefix):
        if i==n:
            yield prefix
            return
        for y in combinations_with_replacement(range(i+1,n),d[i]):
            e=d[:]
            for j in y:e[j]-=1
            if min(e)>=0:
                yield from step(i+1,e,prefix+tuple(i*n+j for j in y))
    yield from step(0,[k]*n,())


def actions(n):
    for P in permutations(range(1,n//2)):
        for flip in range(0,1<<(n//2)):
            q=[2*j+(u^(flip>>i&1)) for i,j in enumerate((0,)+P) for u in [0,1]]
            yield [min(i,j)*n+max(i,j) for i in q for j in q]


def adj(n,E):
    out=[0]*n
    for a,b in E:
        out[a]|=1<<b;out[b]|=1<<a
    return out


def parts(A,S):
    ret=[]
    while S:
        X=U=S&-S
        while U:
            T=0
            for i in bits(U):T|=A[i]&S
            U=T&~X;X|=T
        ret.append(X);S^=X
    return ret


def cut(E,S):
    return sum((S>>x^S>>y)&1 for x,y in E)


def pm(n,E):
    @lru_cache(None)
    def solve(U):
        if not U:return (0,)
        v=next(bits(U))
        return tuple(z|1<<i for i,(a,b) in enumerate(E)
                     if v in (a,b) and U>>a&1 and U>>b&1
                     for z in solve(U^1<<a^1<<b))
    return solve((1<<n)-1)


def binary_profiles(n,D,P):
    # Equations p(N)=1 on all N avoiding f, M labels fixed to zero by switching.
    m=n//2
    basis={}
    def reduce(x):
        while x>=2 and x.bit_length() in basis:x^=basis[x.bit_length()]
        return x
    # Enumerate binary values on a maximal independent family of residual rows.
    for N in P:
        if not N>>len(D)&1:
            r=reduce(2*(N% (1<<len(D)))+1)
            assert r!=1
            if r:basis[r.bit_length()]=r
    def branch(i,odd):
        if i==len(P):
            for t in range(m+1):
                for mask in range(1<<m):
                    if mask.bit_count()==t and not any(mask&y==mask for y in odd):
                        return t,odd
        N=P[i];r=reduce(2*(N% (1<<len(D))))
        fixed=N>>len(D)
        if r<2:return branch(i+1,odd+[fixed] if r else odd)
        j=r.bit_length()
        basis[j]=r
        left=branch(i+1,odd)
        basis[j]=r^1
        right=branch(i+1,odd+[fixed])
        del basis[j]
        return max(left,right)
    return branch(0,[])


def run(n,k):
    U=(1<<n)-1
    M=[(i,i+1) for i in range(0,n,2)]
    A=list(actions(n));seen=set();stat=Counter()
    odd=[S for S in range(1,U,2) if S.bit_count()%2]
    best=0
    for E in regular(n,k):
        stat['labelled']+=1
        if E in seen:continue
        stat['orbits']+=1
        seen.update(tuple(sorted(p[x] for x in E)) for p in A)
        D=[divmod(x,n) for x in E]
        if min(cut(D,S) for S in odd)<k:continue
        G=D+M
        d,h,g=[adj(n,Q) for Q in (D,D+M[1:],G)]
        if len(parts(g,U))>1:continue
        stat['valid connected G']+=1
        if any(cut(G,S)==k+1 for S in odd if 1<S.bit_count()<n-1):continue
        stat['terminal']+=1
        disc=len(parts(d,U))>1
        stat['terminal disconnected D']+=disc
        assert len(parts(h,U))==1
        if n>=6:
            assert all(cut(G,S)>2 for S in range(1,U))
        P=pm(n,G)
        fd=1<<len(D)
        Hpm=[a for a in P if not a&fd]
        Hall=0
        for a in Hpm:Hall|=a
        unusable=(((1<<len(G))-1)^fd)&~Hall
        sig=binary_profiles(n,D,P)
        assert sig is not None
        t,profile=sig
        stat['pins '+str(t)]+=1
        if t>best:
            best=t
            if t>1:print('t',t,'n,k,D',n,k,D,'odd fixed masks',profile)
        assert t<=17
        # Check all barriers directly. In a bipartite G the all-singleton
        # case can put f across the bipartition and follows another argument.
        colors={0:0}
        for _ in range(n):
            for a,b in G:
                if a in colors:colors[b]=1-colors[a]
                elif b in colors:colors[a]=1-colors[b]
        bip=all(colors[a]!=colors[b] for a,b in G)
        if bip:
            stat['bip']+=1
            if n>=6 or not disc:assert not unusable
            assert t==1
            continue
        stat['brick']+=1
        barriers={}
        for B in range(1,U):
            if B.bit_count()<2:continue
            cc=parts(h,U^B)
            if sum(x.bit_count()%2 for x in cc)!=B.bit_count():continue
            barriers[B]=cc
        maximal=[B for B in barriers if not any(B!=Z and B&Z==B for Z in barriers)]
        special=False
        for B in maximal:
            cc=barriers[B]
            assert len(cc)==B.bit_count()
            assert not B&3 and all(X&3!=3 for X in cc)
            inside=sum(1 for u,v in M[1:] if (B>>u&1) and (B>>v&1))
            assert sum((cut(M,x)-1)//2 for x in cc)+inside==1
            big=[x for x in cc if x.bit_count()>1]
            assert len(big)<=1 and all(cut(D,x)==k and cut(M,x)>=3 for x in big)
            if not big:special=True
        stat['maxBarrier '+str(len(maximal))]+=1
        if special:
            assert unusable.bit_count()==1
            assert t==1
            stat['special']+=1
        else:
            assert not unusable
            assert len(maximal)<=2
            patch=[]
            for B in maximal:
                I=sum(x for x in barriers[B] if x.bit_count()==1)
                assert I&3
                if I&3==3:
                    stat['both endpoints in one patch']+=1
                    if stat['both endpoints in one patch']==1:print('both',D,'B',list(bits(B)),'I',list(bits(I)))
                patch.append(B|I)
            if len(patch)==2:assert not patch[0]&patch[1]
    print('n k',n,k,dict(stat),flush=True)


if __name__=='__main__':
    for n,k in product((4,6,8),(1,2,3)):run(n,k)


def petersen():
    D=[(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]+[(i,5+i) for i in range(5)]
    M=[(0,2),(3,4),(7,9),(8,5),(1,6)]
    red=sum(1<<e for e in (0,1,2,14))
    A=pm(10,D+M)
    assert min(cut(D,S) for S in range(1024) if S.bit_count() in [3,5,7])==5
    bad=[x for x in A if (x&red).bit_count()%2]
    assert all(x>>15&1 for x in A if x not in bad)
    assert all(any(x>>e&1 for x in bad) for e in range(15,20))
    assert not any(x>>15&3==3 for x in bad)
    assert binary_profiles(10,D,A)[0]==2
    print('Petersen',len(A),'PM, odd',len(bad),'containing f and odd',[list(bits(t)) for t in bad if t>>15&1])


if __name__=='__main__':petersen()
