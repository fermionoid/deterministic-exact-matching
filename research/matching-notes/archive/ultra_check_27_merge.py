"""Check the Tutte estimates on forced subsets and on the disconnected family."""
from ultra_check_27_pin import cut,parts,adj,pm,bits
from ultra_check_27_split import family,match,far,cycle
from collections import Counter
from functools import lru_cache


def submasks(S):
    x=S
    while True:
        yield x
        if not x:return
        x=(x-1)&S


def restrict_pm(E,U):
    @lru_cache(None)
    def solve(X):
        if not X:return (0,)
        v=next(bits(X))
        return tuple(y|1<<e for e,(a,b) in enumerate(E) if v in (a,b) and
                     (X>>a&1) and (X>>b&1) for y in solve(X^1<<a^1<<b))
    return solve(U)


def check(D,M,k,c,U,f,S,cc):
    X=adj(2*len(M),D)
    b=cut(D,U)
    assert len(cc)==S.bit_count()+2 and all(A.bit_count()%2 for A in cc)
    assert all(restrict_pm(D+[e for e in M if e!=f],A^(1<<x)) for A in cc for x in bits(A))
    inside=sum((S>>a&1) and (S>>v&1) for a,v in D)
    leave=sum((S>>a&1) and not (U>>v&1) for x,y in D for a,v in [(x,y),(y,x)])
    ex=sum(cut(D,A)-k for A in cc)+2*inside
    assert ex==b-2*k-2*leave and ex>=0
    star=[];groups=[];exception=[]
    for A in cc:
        links=[(a,v) for x,y in M for a,v in [(x,y),(y,x)] if A>>a&1 and not (A>>v&1)]
        assert len(links)==1
        x,v=links[0]
        assert k<=cut(D,A)<=b-k and cut(D,A^(1<<x))<=b
        if x in f:
            star.append(A)
        else:
            assert S>>v&1
            R=A|(1<<v)
            groups.append((A,x,v,R))
            if len(parts(X,A))>1:exception.append(R)
    assert len(star)==2
    assert sum(cut(D,R) for R in exception)<=(2*k+1)*b+2*k*c
    q=len(groups)
    adjmat=[sum(1<<j for j,(B,_,_,_) in enumerate(groups) if X[v]&B) | (1<<i)
            for i,(A,x,v,R) in enumerate(groups)]
    for a in range(q):
        for i in range(q):
            if adjmat[i]>>a&1:adjmat[i]|=adjmat[a]
    for i,(A,x,v,R) in enumerate(groups):
        if any(i!=j and adjmat[i]>>j&1 and adjmat[j]>>i&1 for j in range(q)):
            assert X[v]>>x&1
    if q<=10:
        for T in range(1<<q):
            if any((adjmat[j]&T) and not T>>j&1 for j in range(q)):continue
            R=sum(groups[i][-1] for i in bits(T))
            assert cut(D,R)<=6*b
    return len(exception)


def extreme(t):
    # t five-cycles, t-2 separators, and a single pair pinned outside U.
    assert t>=3
    n=6*t
    D=cycle(4*t)
    M=[];S=0
    for i in range(t):
        a=4*i;d=4*t+2*i
        D.extend([(d,d+1)]*2)
        M.extend([(a,d),(a+2,d+1)])
        if i<t-2:
            S|=1<<(a+3)
            M.append((a+3,a+9))
    f=(1,5);T=(4*t-5,4*t-1)
    M.extend([f,T])
    assert len(M)==3*t and len({x for e in M for x in e})==n
    assert far(D,M)==(1<<len(M))-1
    U=((1<<n)-1)^(1<<T[0])^(1<<T[1])
    # Peel the last uncovered group using parity, to avoid enumerating
    # partial matchings on the whole family. Enumerate also for small t.
    A=adj(n,D+M[:-2])
    cc=parts(A,U^S)
    assert len(cc)==t and all(x.bit_count()==5 for x in cc)
    assert cut(D,U)==4 and all(cut(D,x)==2 for x in cc)
    assert len(parts(adj(n,D),(1<<n)-1))==t+1
    assert check(D,M,2,t+1,U,f,S,cc)==t-2
    for i in range(t):
        main=((1<<3)-1)<<(4*i)
        patch=main|(3<<(4*t+2*i))
        assert patch in cc
        assert len(restrict_pm(D+M,patch^(1<<(4*i+1))))==1
        if i>=2:
            v=4*i-5
            assert cut(D,patch|(1<<v))==4
            assert not (adj(n,D)[v]&patch)
            assert all(j//4<i for j in bits(adj(n,D)[v]))
    if t<=8:assert len(restrict_pm(D+M,U))==1
    print('t, b, sum odd cuts, nonstar exceptional sum, old group bound, new group bound',
          t,4,2*t,4*(t-2),40,40+4*(t+1))


def small():
    stat=Counter()
    for n,D in family():
        if n>8:continue
        k=2*len(D)//n
        c=len(parts(adj(n,D),(1<<n)-1))
        for M in match(set(range(n))):
            F=far(D,M)
            for mask in range(1,1<<len(M)):
                if not F&mask:continue
                U=sum((1<<M[j][0])|(1<<M[j][1]) for j in bits(mask))
                if any((N>>len(D))&(F&mask)!=(F&mask) for N in restrict_pm(D+M,U)):continue
                stat['forced subsets']+=1
                for i in bits(F&mask):
                    f=M[i]
                    A=adj(n,D+M[:i]+M[i+1:])
                    found=[]
                    for S in submasks(U):
                        if any(S&z==S for z in found):continue
                        cc=parts(A,U^S)
                        if sum(x.bit_count()%2 for x in cc)>S.bit_count():
                            found.append(S)
                            stat['maximal S']+=1
                            stat['exceptions']+=check(D,M,k,c,U,f,S,cc)
                    assert found
    print(dict(stat))


if __name__=='__main__':
    for t in [3,7,8,13,32]:extreme(t)
    small()
