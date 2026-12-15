"""Compare explicit perfect-match enumeration with a boundary-indexed table.
The threshold is chosen by exhaustive minimum-bottleneck bracketing of an
optimum witness. The large theoretical bound is not used as evidence.
"""
from random import Random
from functools import lru_cache
from collections import Counter
from ultra_check_27_pin import pm,cut,bits,parts,adj
from ultra_check_27_split import family


def potential(n,E,H,c):
    # 2n signed nodes with a common implicit source. Return doubled potentials.
    A=[]
    for j,(x,y) in enumerate(E):
        for u,v in [(x,y),(y,x)]:
            A.append((n+v,u,c[j]))
            if j in H:A.append((u,n+v,-c[j]))
    z=[0]*(2*n)
    for _ in range(2*n):
        changed=False
        for u,v,t in A:
            if z[v]>z[u]+t:
                z[v]=z[u]+t
                changed=True
        if not changed:return [z[i]-z[i+n] for i in range(n)]
    return None


def instance(n,D,rng):
    E=[];H=[]
    for e in D:
        a=tuple(sorted(e))
        if a not in E:E.append(a)
        H.append(E.index(a))
    extra=[(x,y) for x in range(n) for y in range(x+1,n) if rng.randrange(4)==0]
    extra.extend(rng.choices(E,k=3))
    E+=extra
    H=set(H)
    label=[rng.randrange(2) for _ in E]
    offset=[rng.randint(-1,1)*(1<<rng.choice([5,60,177,1024])) for _ in range(n)]
    c=[offset[u]+offset[v]+(0 if i in H else rng.choice([0,1,2,5,1<<1200]))
       for i,(u,v) in enumerate(E)]
    pi=potential(n,E,H,c)
    assert pi is not None
    rc=[2*c[i]-pi[u]-pi[v] for i,(u,v) in enumerate(E)]
    assert min(rc)>=0 and all(not rc[j] for j in H)
    U=(1<<n)-1
    def key(X):
        return (sum(c[i] for i in bits(X)),sum(1 for i in bits(X) if i not in H))
    P=pm(n,E)
    assert all(2*key(X)[0]==sum(rc[i] for i in bits(X))+sum(pi) for X in P)
    parity={X:sum(label[i] for i in bits(X))%2 for X in P}
    cost={};best={}
    for t in range(2):
        if t not in parity.values():continue
        X=min((Y for Y in P if parity[Y]==t),key=key)
        cost[t]=key(X)[0];best[t]=X
        assert all((X&Y)==X or all(i in H for i in bits(X&~Y))
                   for Y in P if parity[Y]==t and all(i in H for i in bits(Y&~X)))
    @lru_cache(None)
    def bottleneck(Q):
        vertices=sum((1<<E[i][0])+(1<<E[i][1]) for i in bits(Q))
        root=cut(D,vertices)
        if Q.bit_count()==1:return root
        value=10**8
        x=(Q-1)&Q
        while x:
            if x&(Q&-Q):value=min(value,max(bottleneck(x),bottleneck(Q^x)))
            x=(x-1)&Q
        return max(root,value)
    K=max(bottleneck(X) for X in best.values())
    def table(K):
        sets={S for S in range(1,U+1) if not S.bit_count()%2 and cut(D,S)<=K}
        dp={}
        for s in sorted(sets,key=int.bit_count):
            B={}
            if s.bit_count()==2:
                for i,(u,v) in enumerate(E):
                    if s==1<<u|1<<v:B[label[i]]=min(B.get(label[i],c[i]),c[i])
            else:
                a=(s-1)&s
                while a:
                    if a&(s&-s) and a in dp and s^a in dp:
                        for p,x in dp[a].items():
                            for q,y in dp[s^a].items():
                                B[p^q]=min(B.get(p^q,x+y),x+y)
                    a=(a-1)&s
            dp[s]=B
        return dp[U]
    assert table(K)==cost
    return K, K>0 and table(K-1)!=cost,len(P),len(cost)


if __name__=='__main__':
    rng=Random(27027);stat=Counter()
    for n,D in family():
        for i in range(12):
            K,miss,tot,valid=instance(n,D,rng)
            stat['instances']+=1;stat['PM']+=tot;stat['loss at K-1']+=miss
            stat['max K']=max(K,stat['max K'])
            stat['one parity only']+=valid==1
    print(dict(stat))
    # A triangle inside K4 forces half-integral potentials on zero-reduced-cost edges.
    E=[(x,y) for x in range(4) for y in range(x+1,4)]
    assert potential(4,E,set(range(6)),[1]*6)==[1]*4
    assert potential(4,E+[(0,1)],set(range(6)),[1]*6+[0]) is None
