"""Find maximum nonsingular disjoint blocks and evaluate the diagonal residual."""
from itertools import combinations
from random import Random
from collections import Counter

def total(values):
    z=0
    for x in values:
        z^=x
    return z


def rank(X):
    pivots={}
    for x in X:
        while x:
            j=x.bit_length()-1
            if j not in pivots:
                pivots[j]=x
                break
            x^=pivots[j]
    return len(pivots)


def block(C):
    # Independent oracle: maximize rank with all columns outside row set.
    n=len(C)
    best=([],[])
    for s in range(1,n//2+1):
        for A in combinations(range(n),s):
            if s<=len(best[0]):
                continue
            B=[]
            vec=[]
            for j in range(n):
                if j in A:
                    continue
                v=sum((C[i]>>j&1)<<i for i in A)
                if rank(vec+[v])>len(B):
                    B.append(j)
                    vec.append(v)
            if len(B)==len(A):
                best=A,tuple(B)
                break
    return best


def g(C,s):
    return sum((1,-1)[(c&s).bit_count()%2] for i,c in enumerate(C) if s>>i&1)


def check(C,T,stat):
    n=len(C)
    A,B=block(C)
    r=len(A)
    stat['tested']+=1
    stat['max_r']=max(r,stat['max_r'])
    # Reconstruct U by row matching rather than matrix inversion.
    mask=sum(1<<j for j in B)
    rows=[0]
    for i in A:
        rows.extend([x^C[i] for x in rows])
    mapping={x&mask:x for x in rows}
    assert len(mapping)==1<<r
    U=[mapping[x&mask] for x in C]
    assert rank(U)==r
    outside=set(range(n))-set(A)-set(B)
    outmask=sum(1<<i for i in outside)
    y=[x^u for x,u in zip(C,U)]
    assert all(y[i]==0 for i in A) and not any(v&mask for v in y)
    assert not any(y[i] & outmask & ~(1<<i) for i in outside)
    u=[((row>>i)&1) if i in outside else 0 for i,row in enumerate(y)]
    R=[y[i]^(u[i]<<i) for i in range(n)]
    assert rank(R)<=2*r and rank([R[i]^U[i] for i in range(n)])<=3*r
    stat['sharp_residual']+=r>0 and rank(R)==2*r
    stat['sharp_full']+=r>0 and rank([R[i]^U[i] for i in range(n)])==3*r
    if T is None:
        return
    if any(g(C,s)==0 and all((s&t).bit_count()%2==0 for t in T)
           for s in range(1,1<<n)):
        return
    q=len(T)
    stat['satisfies']+=1
    assert min(u.count(0),u.count(1))<=3*r+q
    few=min(sum(u[i]==a for i in outside) for a in (0,1))
    assert few<=r+q
    assert min(rank(C),rank([v^(1<<i) for i,v in enumerate(C)]))<=4*r+q


def example(n):
    # Adding a nonzero diagonal on pivot rows is not guaranteed to give
    # a rank-r representation of the whole matrix.
    C=[1<<((i+1)%n) for i in range(n)]
    A,B=block(C)
    return len(A),min(rank([v^((m>>i&1)<<i) for i,v in enumerate(C)]) for m in range(1<<n))


if __name__=="__main__":
    stats=Counter()
    for M in range(1<<16):
        check([(M>>(4*i))&15 for i in range(4)],(15,3),stats)
    print("all 4 by 4",dict(stats),flush=True)
    rng=Random(7102)
    stats=Counter()
    for _ in range(650):
        n=rng.randint(5,11)
        q=rng.randint(2,min(n,6))
        T=[(1<<n)-1]+[rng.getrandbits(n) for i in range(q-1)]
        C=[rng.getrandbits(n) for _ in range(n)]
        check(C,T,stats)
    print("random",dict(stats))
    print("three-cycle",example(3))
    assert example(3)==(1,2)
