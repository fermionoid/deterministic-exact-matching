"""Direct multiset identity and local candidate checks for matchings using many exits."""
from collections import Counter
from itertools import combinations
from functools import lru_cache


def split_check(size,dsize):
    n=size+dsize
    s=size//2
    S=set(range(size))
    D=set(range(size,n))
    beta=-5
    C=[(i,(i+1)%size) for i in range(size)]
    matching=[(i,i+1) for i in range(size,n,2)]
    fixed={tuple(sorted(pair)) for pair in C+matching}
    E=C+matching+[(a,b) for a,b in combinations(range(n),2) if (a,b) not in fixed]
    E+=[C[0],matching[0]]  # Different IDs, same endpoints. A D two-cycle is possible.
    w=[beta if i<size+len(matching) or (u==0 and v in D)
       else beta+(3*u+5*v+i)%11 for i,(u,v) in enumerate(E)]
    p=[1 if i<size else ((3*i+u*v)%5)%2 for i,(u,v) in enumerate(E)]
    P=set(range(size,size+len(matching)))
    A=(n//2)*beta
    pi=(sum(p[i] for i in P)+s)%2
    adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E):
        adj[a].append((b,i))
        adj[b].append((a,i))
    def enum(vs):
        if not vs:
            yield ()
            return
        a=min(vs)
        for b,i in adj[a]:
            if b in vs:
                for L in enum(vs-{a,b}):
                    yield (i,)+L
    def fee(M):
        return sum(w[i] for i in M)
    def parity(M):
        return sum(p[i] for i in M)%2
    def ring(h):
        return {(h+2*j+1)%size for j in range(s)}
    def hole(M):
        used={v for i in M for v in E[i]}
        assert len(M)==n//2 and len(used)==n-1
        a,=set(range(n))-used
        return a
    @lru_cache(None)
    def cheapest(x,y):
        return min(fee(L) for L in enum(D-{x,y}))
    def key(i):
        # The cycle edges are the only coordinates whose formal fees and
        # labels are to be identified.
        return 0 if i<size else i
    hist=Counter()
    tally=Counter()
    for t in range(n):
        minimum=None
        for M in enum(set(range(n))-{t}):
            cm=fee(M)
            minimum=cm if minimum is None else min(minimum,cm)
            ext={}
            internal=set()
            outside=set()
            for i in M:
                a,b=E[i]
                if a in S and b in S:
                    internal.add(i)
                elif a in D and b in D:
                    outside.add(i)
                else:
                    ext[b if b in D else a]=(i,a if a in S else b)
            hist[len(ext)]+=1
            # Residual for the integer coefficient identity, C edges collapsed.
            balance=Counter(key(i) for i in M)
            balance.subtract(P)
            balance[0]-=s
            inc=sum(w[i]-beta for i in internal)
            paritysum=sum(p[i]^1 for i in internal)
            for i in internal:
                balance[key(i)]-=1
                balance[0]+=1
            left=P^outside
            remaining=set(ext)|({t} if t in D else set())
            count_pairs=count_special=0
            while left:
                J={left.pop()}
                live=set(E[next(iter(J))])
                while True:
                    more={i for i in left if live.intersection(E[i])}
                    if not more:
                        break
                    J|=more
                    left-=more
                    live|={v for i in more for v in E[i]}
                ends=live & remaining
                remaining-=ends
                L=P^J
                if not ends:
                    N=L|ring(0)
                    assert hole(N)==0
                    tally['cycles']+=1
                    tally['parallel 2-cycles']+=len(J)==2
                elif t in ends:
                    assert len(ends)==2
                    x,=ends-{t}
                    e,a=ext[x]
                    N=L|{e}|ring(a)
                    assert hole(N)==t
                    count_special+=1
                    tally['special']+=1
                else:
                    x,y=sorted(ends)
                    (e,a),(f,b)=ext[x],ext[y]
                    Q=ring(a)
                    drop,=[i for i in Q if b in E[i]]
                    N=L|{e,f}|(Q-{drop})
                    assert hole(N) in S
                    reduced=L|{e}|Q
                    assert hole(reduced)==y
                    assert parity(N)^parity(reduced)==p[f]^1
                    assert fee(reduced)-fee(N)==beta-w[f]<=0
                    assert cheapest(x,y)<=fee(L)
                    count_pairs+=1
                    tally['paired exits']+=1
                assert fee(N)>=A
                inc+=fee(N)-A
                paritysum+=parity(N)^pi
                balance.subtract(key(i) for i in N)
                balance.update(P)
                balance[0]+=s
            assert count_special==int(t in D) and not remaining
            assert len(internal)==s-count_pairs
            assert not any(balance.values()),(M,balance)
            assert inc==cm-A and paritysum%2==parity(M)^pi
        assert minimum==A
    print('n,|S|,|D|,total',n,size,dsize,sum(hist.values()))
    print('exit histogram',sorted(hist.items()),'pieces',dict(tally))


if __name__=='__main__':
    split_check(5,6)
    split_check(7,6)
    split_check(5,8)
