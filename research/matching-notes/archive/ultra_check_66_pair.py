"""Pair construction and witnesses vs all reachable XOR sums."""
from itertools import combinations
from random import Random
from collections import Counter
from functools import reduce
from operator import xor


def total(A):
    return reduce(xor,A,0)


def span(V):
    # Direct table, not elimination; small-instance oracle only.
    D={0:0}
    for j,v in enumerate(V):
        if v not in D:
            D.update({z^v:c|(1<<j) for z,c in D.items()})
    return D


def affine(X):
    return len(span([x^X[0] for x in X])).bit_length()-1


def normalized(n,d0):
    def gen(t,d):
        if len(t)==n:
            yield t,d
            return
        for i in range(1<<d):
            yield from gen(t+(i,),d)
        if d<d0:
            yield from gen(t+(1<<d,),d+1)
    return gen((0,),0)


def reach(X):
    R=[{0}]+[set() for _ in X]
    for i,x in enumerate(X):
        for j in range(i,-1,-1):
            R[j+1].update(k^x for k in R[j])
    return R


stats=Counter()


def pair(X,d):
    free=list(range(len(X)))
    pairs=[]
    while len(pairs)<d:
        W=span([X[i]^X[j] for i,j in pairs])
        assert len(W)==1<<len(pairs)
        pick=next(((i,j) for i,j in combinations(free,2) if X[i]^X[j] not in W),None)
        if pick:
            pairs.append(pick)
            free.remove(pick[0])
            free.remove(pick[1])
            stats['direct']+=1
            continue
        out=[h for h,(i,j) in enumerate(pairs) if X[i]^X[free[0]] not in W]
        assert out
        if len(free)==2 and not total(X):
            stats['defect']+=1
            pairs.append(tuple(free))
            free=[]
            break
        pick=next(((h,i,j) for h in out for i,j in combinations(free,2)
                   if (W[X[i]^X[j]]>>h)&1==0),None)
        if pick:
            h,i,j=pick
            a,b=pairs.pop(h)
            pairs.extend(((a,i),(b,j)))
            stats['two_swap' if len(free)==2 else 'three_swap']+=1
            free.remove(i)
            free.remove(j)
        else:
            assert len(free)==2 and total(X)
            i=out[0]
            j=next(h for h in range(len(pairs)) if (W[total(X)]>>h)&1)
            assert j not in out
            a,b=pairs[i]
            c,e=pairs[j]
            pairs[i]=(a,c)
            pairs[j]=(b,e)
            pairs.append(tuple(free))
            stats['cross_swap']+=1
            free=[]
    assert sorted(free+[z for p in pairs for z in p])==list(range(len(X)))
    return pairs,free


def validate(X,k,y,ids):
    assert len(set(ids))==len(ids)==k
    assert total(X[i] for i in ids)==y


def solve(X,d,all_targets=True):
    m=len(X)
    assert affine(X)==d
    pairs,free=pair(X,d)
    U=[X[i] for i,j in pairs]
    V=[X[i]^X[j] for i,j in pairs]
    W=span(V)
    defect=(m==2*d and total(X)==0 and d!=0)
    assert len(W)==1<<(d-int(defect))
    R=reach(X)
    tests=range(1<<d) if all_targets else (0,(1<<d)-1)
    for k in range(d,m-d+1):
        fixed=free[:k-d]
        z0=total(U)^total(X[i] for i in fixed)
        if not defect:
            assert len(R[k])==1<<d
        for y in tests:
            z=y^z0
            if z in W:
                a=W[z]
                ans=fixed+[p[a>>i & 1] for i,p in enumerate(pairs)]
            else:
                assert defect
                ans=matrix_solve(X,pairs,U,W,z)
            assert (ans is not None)==(y in R[k])
            stats['queries']+=1
            if ans is not None:
                validate(X,k,y,ans)
            else:
                stats['no']+=1


def matrix_solve(X,pairs,U,W,z):
    d=len(pairs)
    t=next(i for i in range(1<<d) if i not in W)
    w=W[z^t]
    b=[int((u^U[0]) not in W) for u in U]
    C=[W[u^U[0]^(bj*t)] for u,bj in zip(U,b)]
    for h in (2,4,6):
        for I in combinations(range(d),h):
            if not sum(b[j] for j in I)%2:
                continue
            f=[total(((w^C[i]^C[j])>>i)&1 for j in I if i!=j) for i in I]
            a=w^total(C[j] for j in I)
            assert f==[(a>>i)&1 for i in I]
            if 2*sum(f)!=h:
                continue
            stats['exception'+str(h)]+=1
            return [x for i,p in enumerate(pairs) for x in
                    (p if i in I and (a>>i)&1 else () if i in I else (p[a>>i & 1],))]
    return None


def main():
    for m in range(1,9):
        for X,d in normalized(m,m//2):
            solve(X,d)
            stats['lists']+=1
    print("canonical",dict(stats),flush=True)
    assert stats['cross_swap'] and stats['defect'] and stats['two_swap']
    stats.clear()
    rnd=Random(6602)
    for i in range(360):
        d=rnd.randrange(4,11)
        m=2*d+(rnd.randrange(4) if i%3==0 else 0)
        X=[0]+[1<<j for j in range(d)]
        X.extend(rnd.randrange(1<<d) for _ in range(m-d-1))
        if i%3==1:
            X[-1]=total(X[:-1])
        rnd.shuffle(X)
        solve(X,d,i<100 or d<=6)
    print("random",dict(stats))


if __name__=='__main__':
    main()
