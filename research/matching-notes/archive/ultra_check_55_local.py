"""Canonicalize two alternating paths and exhaust a third. No graph packages."""
from itertools import combinations,permutations,product
from functools import lru_cache
from collections import Counter
def signed(seq):
    for p in permutations(seq):
        for b in product((0,1),repeat=len(p)):
            yield tuple(2*x+i for x,i in zip(p,b))
def first(t):
    return tuple(range(0,2*t,2))
def second(t,s):
    # First path uses t pairs, second path introduces s more.
    # The private pairs are named and oriented in order.
    for h in range(0,t+1):
        for shared in combinations(range(t),h):
            for P in signed(shared):
                for slots in combinations(range(h+s),s):
                    j=0;k=0;v=[]
                    for i in range(h+s):
                        if i in slots:v.append(2*(t+j));j+=1
                        else:v.append(P[k]);k+=1
                    if v:yield tuple(v)
def third(t,n):
    for h in range(t+1):
        for shared in combinations(range(t),h):
            for P in signed(shared):
                for slots in combinations(range(h+n-t),n-t):
                    a=iter(first(n)[t:]);b=iter(P)
                    W=tuple(next(a) if i in slots else next(b) for i in range(h+n-t))
                    if W:yield W
def join(n,P):
    adj=[1<<(i^1) for i in range(2*n)]
    for Q in P:
        for x,y in zip(Q,Q[1:]):
            adj[x^1]|=1<<y;adj[y]|=1<<(x^1)
    @lru_cache(None)
    def pm(X):
        if not X:return 1
        a=X&-X;Y=X^a;B=adj[a.bit_length()-1]&Y
        z=0
        while B:
            b=B&-B;B-=b;z+=pm(Y^b)
            if z>=2:break
        return z
    U=(1<<(2*n))-1
    if pm(U)!=1:return 0
    for A,B in combinations(P,2):
        x=A[0];y=B[-1]^1
        if x!=y and pm(U^(1<<x)^(1<<y)):return 1
    return 2
def facts(P):
    W=[tuple(x//2 for x in Q) for Q in P]
    if len(P)==3:assert not set(W[0])&set(W[1])&set(W[2])
    for i,Q in enumerate(W):
        seen=[j for x in Q for j,R in enumerate(W) if i!=j and x in R]
        assert seen==sorted(seen)
    stats=Counter()
    for i,j in combinations(range(len(P)),2):
        I=set(W[i])&set(W[j])
        if not I:continue
        p=min(x for x,v in enumerate(W[i]) if v in I)
        q=max(x for x,v in enumerate(W[j]) if v in I)
        assert P[i][p]==(P[j][q]^1)
        xs=P[i][:p+1]+tuple(x^1 for x in reversed(P[j][:q]))
        ys=tuple(x^1 for x in reversed(P[j][q:]))+P[i][p+1:]
        for path in [xs,ys]:
            assert len(set(x//2 for x in path))==len(path)
        stats['common']+=1
        if len(I)>1:stats['multi']+=1
        if set(P[i])&set(P[j]):stats['same']+=1
    return stats
def scan(n,three):
    C=Counter()
    for t in range(1,n+1):
        P=first(t)
        for u in (range(t,n+1) if three else [n]):
            for Q in second(t,u-t):
                b=join(u,(P,Q))
                if b!=2:continue
                for W in (third(u,n) if three else [None]):
                    A=(P,Q,W) if three else (P,Q)
                    C['candidate']+=1
                    if three and join(n,A)!=2:continue
                    C['ok']+=1
                    C.update(facts(A))
                    if three and all({x//2 for x in B}&{x//2 for x in D} for B,D in combinations(A,2)):
                        C['clique']+=1
    return dict(sorted(C.items()))
if __name__=='__main__':
    for t in [False,True]:
        for n in range(1,6 if t else 7):
            print('triple' if t else 'pair',n,scan(n,t),flush=True)

