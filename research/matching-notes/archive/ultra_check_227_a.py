"""Independent local checks of budget_cut.md; no mainline imports. Python 3.11."""
from itertools import combinations,product
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from math import ceil

def numbers():
    rho=F(1,8); n=4*10**60*8**6; b=F(1,10**60)*rho**6*n
    l=F(1,10**18)*rho**2*n; K=ceil(10**17/rho**2)
    m=K+1; u=(n-2*m-2)//4
    assert b==4 and b<m<n//2 and m%2 and 4*u+2==n-2*m
    assert u+1>=rho*n and l*K==n//10 and 1+3*n/l>K and 1+3*n/(100*l)<=K
    print('constants',b,K,m,l*K==n//10)
    # Verify small versions of the counterexample by direct enumeration.
    for size,arm in [(3,3),(5,5),(7,6)]:
        n0=4*arm+2
        Q=2*arm+1
        S=set(range(n0,n0+size)); T=set(range(n0+size,n0+2*size))
        E=[];N=set()
        def edge(x,y,take=False):
            e=frozenset((x,y))
            if take:N.add(e)
            E.append(e)
        for i in range(n0):
            edge(i,(i+1)%n0,(i<Q and i%2) or (Q<i and i%2==0))
        for i in range(size):
            for start in (n0,n0+size):
                edge(start+i,start+(i+1)%size,i%2==1)
            edge(n0+i,n0+size+i,i==0)
        edge(0,n0)
        lam=7
        price=lambda e:lam*((len(e&S)==1)-(n0 in e))
        y=[0]*(n0+2*size);y[n0]=-lam
        P=y.copy()
        for x in range(n0):
            j=min(x,n0-x)
            P[x]=(j+1)//2 if j%2 else -j//2
        assert sum(y)+lam==0 and sum(P)+lam==arm+1
        for e in E:
            assert price(e)==sum(y[v] for v in e)+lam*(len(e&S)==1)
            assert price(e)+(e not in N)>=sum(P[v] for v in e)+lam*(len(e&T)==1)
        def visit(U):
            if not U:
                yield (0,0,0,0)
                return
            u=min(U)
            for e in E:
                if u in e and e<=U:
                    for c,d,x,z in visit(U-e):
                        yield c+price(e),d+(e not in N),x+(len(e&S)==1),z+(len(e&T)==1)
        trials=list(visit(set(range(len(y)))))
        assert min(c for c,d,x,z in trials)==0
        assert min(c+d for c,d,x,z in trials)==arm+1
        assert any(x==z==size and c==lam*(size-1) for c,d,x,z in trials)
        print("scaled gadget",size,arm,len(trials))

def bits(x):
    while x:
        yield x&-x
        x&=x-1

@lru_cache(None)
def odd_part(x):
    if not x:return ((),)
    u=x&-x
    v=x^u
    out=[]
    while True:
        if v.bit_count()%2==0:
            for rest in odd_part(x^u^v):out.append((v|u,)+rest)
        if not v:break
        v=(v-1)&(x^u)
    return tuple(out)

def crosses(x,e):
    return (x&e).bit_count()==1
def K(x,J):
    return sum(crosses(x,e) for e in J)
def proj(x,blocks):
    return sum(1<<i for i,U in enumerate(blocks) if (x&U).bit_count()%2)
def pm(x):
    if not x:
        yield ()
        return
    u=x&-x
    for v in bits(x^u):
        for rest in pm(x^u^v):yield (u|v,)+rest

def block_check(n=8):
    U=2**n-1
    A=tuple(3<<i for i in range(0,n,2))
    O=[s for s in range(1,U) if s.bit_count()%2]
    tight=[s for s in O if K(s,A)==1]
    count=Counter()
    for B in odd_part(U):
        if any(K(b,A)!=1 for b in B):continue
        count['partitions']+=1
        A1={proj(e,B):e for e in A if proj(e,B)}
        assert len(A1)*2==len(B)
        H={s:proj(s,B) for s in O}
        singleton=0
        for s in tight:
            if H[s].bit_count()==1:singleton|=1<<s
        for s,X in H.items():
            assert X.bit_count()%2 and 1<=K(X,A1)<=K(s,A)
            count['projection']+=1
            if s not in tight:continue
            for e,orig in A1.items():
                if e&X==e:assert orig&s==orig
            if X.bit_count()>=5:
                for t in bits(singleton):
                    sup=t.bit_length()-1
                    count['ancestor']+=1
                    assert sup&s!=s
            # Every union of differences, not just the greedy union.
            diffs=[B[i]&~s for i in range(len(B)) if X>>i&1 and B[i]&~s]
            for r in range(1,len(diffs)+1):
                for D in combinations(diffs,r):
                    assert K(sum(D),A)<=2
                    count['differences']+=1
            if X.bit_count()!=3:continue
            e,=[e for e in A1 if X&e==e]
            for B2 in odd_part((1<<len(B))-1):
                if any(K(b,A1)!=1 for b in B2):continue
                M=tuple(sum(B[z.bit_length()-1] for z in bits(b)) for b in B2)
                assert all(K(b,A)==1 for b in M)
                assert proj(s,M)==proj(X,B2)
                if proj(X,B2).bit_count()==3:
                    assert proj(e,B2).bit_count()==2
                    assert proj(e,B2)==proj(A1[e],M)
                count['triple coarsening']+=1
    for J in pm(U):
        for e in A:
            singles=sum(K(e|a,J)==1 for a in bits(U^e))
            assert singles==(n-2 if e in J else 2)
            count['third point']+=1
    print('odd blocks',dict(count))

def price_check(n=10):
    U=2**n-1
    C=[(1<<i)|(1<<((i+1)%n)) for i in range(n)]
    A=C[::2];B=C[1::2]
    subs=[]
    for q in (2,4):
        for J in combinations(C,(n-q)//2):
            union=0
            for e in J:union|=e
            if union.bit_count()==n-q:subs.append((J,U^union))
    checked=Counter()
    for S in range(1,U):
        if S.bit_count()%2==0:continue
        for J,H in subs:
            if K(S,A)==1 and K(S,B)==1:
                anchor,=[S&e for e in A if crosses(S,e)]
                cost=K(S,J)-(not (H&anchor))
                assert abs(cost)<=int(bool(H&(S^anchor)))
                checked['signed']+=1
            else:
                assert K(S,J)-1>=-int(bool(H&S))
                checked['positive']+=1
    print("partial matching prices",dict(checked))
def arms(n=16):
    # A and B use even and odd edge indices on a labelled cycle respectively.
    count=Counter()
    for mask in range(1,1<<n):
        q=mask.bit_count()
        if q<10 or q%2:continue
        E=[x.bit_length()-1 for x in bits(mask)]
        L=[(E[i]-E[i-1])%n for i in range(q)]
        if not all(a%2 for a in L):continue
        Dmax=max(L)
        segments=[[(E[i]-d)%n for d in range(L[i])] for i in range(q)]
        a0=next(i for i,r in enumerate(segments) if 0 in r)
        for t in range(1,n,2):
            a1=next(i for i,r in enumerate(segments) if t in r)
            if min((a1-a0)%q,(a0-a1)%q)<5:continue
            N=set(range(1,t,2))|set(range(t+1,n,2))
            d=min((t+1)//2,(n-t+1)//2)
            # Package cost for one boundary edge, using its phase on both blocks.
            costs=[]
            for i,e in enumerate(E):
                pack={e}
                for k in [i,(i+1)%q]:
                    pack.update(j for j in segments[k][1:] if j%2==e%2)
                assert 2*len(pack)==L[i]+L[(i+1)%q]
                costs.append(len(pack-N))
            def cost(J):return sum(costs[k] for k in J)
            def holes(J):
                used={i for j in J for i in (j,(j+1)%q)}
                assert len(used)==2*len(J)
                return set(range(q))-used
            old={i for i,e in enumerate(E) if e in N}
            def drop(i):
                inc={i,(i-1)%q}&old
                assert len(inc) in (0,2)
                return [{j} for j in inc] if inc else [set()]
            for x,y in product(drop(a0),drop(a1)):
                J=old-x-y
                H=holes(J)
                assert len(H)==2 and cost(J)<=L[a0]+L[a1]
                count['two-hole projections']+=1
                start,=[i for i in H if E[i]%2==0]
                stop,=H-{start}
                length=(stop-start)%q
                assert length%2==1
                for u,v in [(start,stop),(stop,start)]:
                    assert sum(L[(u+i)%q] for i in range((v-u)%q+1))>=2*d-4*Dmax
                pairs=[(start+i)%q for i in range(0,length,2)]
                assert not set(pairs)&J
                assert all(E[e]%2==0 for e in pairs)
                assert all((e+1)%q in J for e in pairs[:-1])
                for k in range(2,len(pairs)+1):
                    for good in combinations(range(len(pairs)),k):
                        M=set(J)
                        for i in range(good[0]):
                            M.remove((pairs[i]+1)%q)
                            M.add(pairs[i])
                        for i in range(good[-1]+1,len(pairs)):
                            M.remove((pairs[i]-1)%q)
                            M.add(pairs[i])
                        H2={pairs[good[0]],(pairs[good[-1]]+1)%q}
                        assert holes(M)==H2
                        bad=sum(L[e]+L[(e+1)%q] for i,e in enumerate(pairs) if i not in good)
                        assert cost(M)<=2*Dmax+bad
                        for left,right in zip(good,good[1:]):
                            G=set(M)
                            for i in range(left,right):
                                G.remove((pairs[i]+1)%q)
                            G.update(pairs[i] for i in range(left+1,right))
                            H4=H2|{(pairs[left]+1)%q,pairs[right]}
                            assert len(H4)==4 and holes(G)==H4
                            assert cost(G)<=2*Dmax+bad
                            count['four holes']+=1
                            if k==2:count['both endpoints reused']+=1
    print('cycle/arms',n,dict(count))

if __name__=='__main__':
    numbers()
    block_check()
    price_check()
    arms()
