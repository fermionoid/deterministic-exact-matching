"""Original-column audit. Check every target incl complementary high side.
Find independent pairs by exhaustive search to separate this audit from round 66.
"""
from itertools import combinations
from collections import Counter
from operator import xor
from functools import reduce
from random import Random


def total(it):
    return reduce(xor,it,0)


def canonical(m):
    def generate(X,d):
        if len(X)==m:
            yield X,d
            return
        for x in range(1<<d):
            yield from generate(X+(x,),d)
        if d<(m+1)//2:
            yield from generate(X+(1<<d,),d+1)
    return generate((0,),0)


def exact(X,k):
    R=[{0}]+[set() for _ in range(k)]
    for x in X:
        for j in range(k-1,-1,-1):
            R[j+1].update(v^x for v in R[j])
    return R[k]


def pairing(X,num,rank):
    def extend(P,rest,D):
        if len(P)==num:
            if len(D)==1<<rank:
                return P,rest,D
            return None
        if len(rest)<2*(num-len(P)):
            return None
        i=rest[0]
        for j in rest[1:]:
            v=X[i]^X[j]
            if v in D and len(P)<rank:
                continue
            R=rest[1:]
            answer=extend(P+[(i,j)],[h for h in R if h!=j],
                D if v in D else {**D,**{u^v:s|(1<<len(P)) for u,s in D.items()}})
            if answer:
                return answer
        return extend(P,rest[1:],D)
    return extend([],list(range(len(X))),{0:0})


def orient(basis,P,X,origin):
    U=[]
    L=[]
    for i,(a,b) in enumerate(P):
        if basis[X[a]^origin]>>i&1:
            a,b=b,a
        p=basis[X[a]^origin]
        assert not(p>>i&1) and basis[X[b]^origin]==p^(1<<i)
        U.append(p)
        L.append((a,b))
    return U,L


def candidate(U,P,extras,values,stats):
    d=len(P)
    ones=(1<<d)-1
    for t in range(min(2,len(extras))+1):
        for E in combinations(extras,t):
            z=total(values[i] for i in E)
            for s in range(t+1,6,2):
                for I in combinations(range(d),s):
                    a=ones^z^total(U[j] for j in I)
                    if 2*sum((a>>i)&1 for i in I)!=s-t-1:
                        continue
                    stats[t,s]+=1
                    selected=list(E)
                    for i,pair in enumerate(P):
                        if i not in I:
                            selected.append(pair[a>>i&1])
                        elif a>>i&1:
                            selected.extend(pair)
                    return selected
    return None


def audit(X,d,stats):
    k=d-1
    m=len(X)
    stats['instances']+=1
    oracle=exact(X,k)
    higher=exact(X,m-k)
    assert {y^total(X) for y in oracle}==higher
    def check(y,ans):
        if ans is None:
            assert y not in oracle
            stats['no']+=1
            return
        assert y in oracle and len(ans)==len(set(ans))==k
        assert total(X[i] for i in ans)==y
        assert total(X[i] for i in range(m) if i not in ans)==y^total(X)
        stats['yes']+=1
    if m==2*d-1:
        W=X+(total(X),)
        middle={}
        for J in combinations(range(m+1),d):
            y=total(W[i] for i in J)^W[-1]
            if m in J:
                ans=[j for j in J if j!=m]
                stats['dummy']+=1
            else:
                ans=[i for i in range(m) if i not in J]
                stats['complement']+=1
            middle[y]=ans
        for y in range(1<<d):
            check(y,middle.get(y))
        return
    if m==2*d and not total(X):
        P,_,_=pairing(X,d,d-1)
        found={}
        for omitted in range(d):
            for mask in range(1<<d):
                ids=[p[(mask>>i)&1] for i,p in enumerate(P) if i!=omitted]
                found[total(X[j] for j in ids)]=ids
        assert len(found)==1<<d
        for y,ans in found.items():
            check(y,ans)
        stats['zero_sum']+=1
        return
    P,E,D=pairing(X,d,d)
    origin=X[E[0]] if E else 0
    U,P=orient(D,P,X,origin)
    extra={j:D[X[j]^origin] for j in E}
    for y in range(1<<d):
        w=D[y^(origin if k%2 else 0)]^total(U)
        if w!=(1<<d)-1:
            h=next(j for j in range(d) if not(w>>j&1))
            plain=[p[(w>>i)&1] for i,p in enumerate(P) if i!=h]
            if total(X[j] for j in plain)!=y:
                stats['bad_line20']+=1
                assert U[h]!=0
            a=w^U[h]
            check(y,[p[(a>>i)&1] for i,p in enumerate(P) if i!=h])
            stats['fast']+=1
        else:
            check(y,candidate(U,P,E,extra,stats))


def main():
    stats=Counter()
    for m in range(1,9):
        for X,d in canonical(m):
            if d>0:
                audit(X,d,stats)
    print("canonical",dict(stats),flush=True)
    assert stats['bad_line20']
    stats=Counter()
    rng=Random(6703)
    for h in range(100):
        d=rng.randrange(3,9)
        m=2*d+rng.randrange(-1,8)
        X=[0]+[1<<i for i in range(d)]
        X.extend(rng.randrange(1<<d) for _ in range(m-len(X)))
        rng.shuffle(X)
        audit(tuple(X),d,stats)
    print("random",dict(stats))
    X=(0,1,4,6,3,7)
    U,P=orient({i:i for i in range(8)},[(0,1),(2,3),(4,5)],X,0)
    assert U==[0,4,3] and (total(U)^2)==5
    assert (X[1]^X[5])==6 and (X[1]^X[4])==2


if __name__=="__main__":
    main()
