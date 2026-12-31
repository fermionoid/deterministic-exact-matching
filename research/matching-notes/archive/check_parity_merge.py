"""Independent exhaustive matchings for testing merge implementations and interval claims."""
from itertools import combinations
from random import Random
from parity_merge import Merge,ids,card
from exchange_atlas import hard
from grid_barrier import dense


def by_holes(M):
    V=M.V
    def gen(left):
        if not left:
            yield 0
            return
        v=next(ids(left))
        for e in ids(M.inc[v]):
            if M.ends[e]&left==M.ends[e]:
                for R in gen(left^M.ends[e]):yield R|(1<<e)
    ans={}
    for k in (0,2):
        for pairs in combinations(range(M.n),k):
            U=sum(1<<i for i in pairs)
            ans[U]=sorted(gen(V^U),key=M.value)
    return ans


def inspect(M,F):
    X=F[0][0]
    Y=next((P for P in F[0] if M.label(P)!=M.label(X)),None)
    if Y is None:return
    u=next(ids(M.ends[next(ids(X&~Y))]))
    base=u
    pairs=[]
    while True:
        a=M.inc[u]&X
        i=next(ids(a))
        x,y,_,_=M.E[i]
        u^=x^y
        b=M.inc[u]&Y
        x,y,_,_=M.E[next(ids(b))]
        u^=x^y
        pairs.append((a,b))
        if u==base:break
    n=len(pairs)
    assert 2*n==card(X^Y)
    good={};direct={};short={};joined={}
    for length in range(1,n+1):
        for i in range(n):
            P=X
            for l in range(length):
                a,b=pairs[(i+l)%n]
                P^=a
                if l+1<length:P^=b
            U=M.V^M.union_points(P)
            same=[Q for Q in F[U] if M.label(P)==M.label(Q)]
            assert P in same
            key=i,length
            good[key]=P==same[0]
            direct[key]=P==F[U][0]
            short[key]=any(card(Q^P)<=4 for Q in same[:same.index(P)])
            joined[key]=good[key] and (length==1 or any(joined[i,j] and joined[(i+j)%n,length-j]
                                                        for j in range(1,length)))
    qualified=True
    failures=0
    for (i,t),v in good.items():
        if not v and any(good[i,j] and good[(i+j)%n,t-j] for j in range(1,t)):
            failures+=1
            if not short[i,t]:qualified=False
    ok=any(joined[i,n] for i in range(n))
    if qualified:assert ok
    return qualified,ok,failures


def compare(n,E):
    S=Merge(n,E)
    Z=by_holes(S)
    expected={}
    for P in Z[0]:
        expected.setdefault(S.label(P),(S.value(P)>>len(E),tuple(ids(P))))
    tags=inspect(S,Z) if Z[0] else None
    found=S.solve()
    for p,(c,F) in found.items():
        assert c==sum(E[j][2] for j in F)
        assert p==sum(E[j][3] for j in F)%2
        assert sorted(v for j in F for v in E[j][:2])==list(range(n))
    if tags is None or tags[1]:assert expected==found
    return sum(map(len,Z.values())),tags,expected==found


def main():
    rng=Random(16215)
    totals=[0]*7
    for n in [0,2,4,6,8,10,12]:
        for repeat in range(10 if n==0 else 55):
            E=[]
            for u,v in combinations(range(n),2):
                for k in (0,1):
                    if rng.random()<(0.05 if k else .44) or not k and repeat%2 and u%2==0 and v==u+1:
                        E.append((u,v,rng.randrange(-12,13),rng.randrange(2)))
            k,z,ok=compare(n,E)
            totals[0]+=1;totals[1]+=k;totals[6]+=ok
            if z is not None:
                a,b,c=z
                totals[2]+=1;totals[3]+=a;totals[4]+=b;totals[5]+=c
    print("graphs/matchings/both/short premise/tree/failed merges/exact",totals,flush=True)
    from exchange_atlas import Atlas
    from atlas_grid import grid,reach,splits
    for n,E,s in (hard(),dense(5,band=3)):
        T=Merge(n,[(a,b,c,s>>j&1) for j,(a,b,c) in enumerate(E)])
        A=Atlas(n,E,s)
        g=grid(A)[0]
        A.close(local=0,ideal=False)
        ans=T.solve()
        expected={p:(c,tuple(ids(P))) for p,(c,P) in A.true[0].items()}
        assert expected==ans
        print(n,len(E),'grid/starting arbitrary/binary',reach(g,True,False),reach(g,True,True),
              splits(g)[0],'missed by finite slide implementation',A.missed(0),
              'merge',ans,flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('run with assertions')
    main()
