"""Sparse modular tangent rank at a path point and an internal random point."""
from random import Random
from collections import Counter
from functools import lru_cache
from itertools import combinations

def ranks(n,E,weights,p=65537):
    allowed=set()
    adj=[[[] for i in range(n)] for c in range(2)]
    for (u,v,c),w in zip(E,weights):
        if u>v:u,v=v,u
        assert (u,v,c) not in allowed
        allowed.add((u,v,c))
        if w:
            adj[c][u].append((v,w));adj[c][v].append((u,-w))
    basis={};m=0
    for c in range(2):
        for i,j in combinations(range(n),2):
            if (i,j,c) in allowed:continue
            # (X^t A + AX)_ij
            r={a*n+i:-w%p for a,w in adj[c][j]}
            r.update({a*n+j:w%p for a,w in adj[c][i]})
            m+=1
            while r:
                b=min(r);val=r[b]
                if b not in basis:
                    inv=pow(val,-1,p)
                    basis[b]={a:x*inv%p for a,x in r.items()}
                    break
                for a,x in basis[b].items():
                    y=(r.get(a,0)-val*x)%p
                    if y:r[a]=y
                    else:r.pop(a,None)
    return m-len(basis)

def counts(n,E):
    adj=[[] for i in range(n)]
    for i,j,c in E:
        adj[i].append((j,c));adj[j].append((i,c))
    @lru_cache(None)
    def calc(s):
        if not s:return Counter({0:1})
        i=(s&-s).bit_length()-1
        z=Counter()
        for j,c in adj[i]:
            if s>>j&1:
                for k,q in calc(s^(1<<i)^(1<<j)).items():z[k+c]+=q
        return z
    return calc((1<<n)-1)

def test(n,r,eh,eo,rng,A):
    L=3*n+2;N=L+n+1;h=n+1;T=h+r
    v=2*n+1
    old=[(i,i+1,1-i%2) for i in range(2*n)]
    new=[(v+i,v+i+1,1-i%2) for i in range(2*L)]
    assert v+2*L+1==2*N
    extra=[]
    for k in range(N+1):
        if k==T:continue
        d=max(0,k-n) if k<T else min(k,L+1)
        j=min(d,L)
        extra.append((2*(k-d),v+2*j,d-j))
    copies=[(w,v+2*h,c) for w,c in eo]
    inc=[(w,v,c) for w,c in eo]
    path=old+new+[extra[0],extra[-1]]
    E=path+extra[1:-1]+copies+eh
    q=counts(v+1,old+eh+inc);q0=counts(v+1,old+inc)
    qj=counts(2*N,E)
    assert q[r]==qj[T] and len(qj)==N+bool(q[r])
    assert counts(2*N,path)==Counter({0:1,N:1})
    d0=ranks(2*N,E,[int(i<len(path)) for i in range(len(E))])
    assert d0==1-int(bool(q0[r])),(d0,q0,n,r,eo,eh)
    d=min(ranks(2*N,E,[rng.randrange(1,65537) for _ in E]) for _ in range(2))
    assert d==1-int(bool(q[r])),(n,r,E,d,q)
    A['graphs']+=1;A['old_PM']+=sum(q.values());A['J_PM']+=sum(qj.values())
    A['NO' if d else 'moved' if d0 else 'already']+=1
    A['rows']+=2*(2*N)*(2*N-1)//2-len(E)
if __name__=='__main__':
    rng=Random(233353);stats=Counter()
    for n in range(1,5):
        for t in range(30):
            r=rng.randrange(1,n+1)
            eh=[(i,j,c) for i,j in combinations(range(2*n+1),2) for c in (0,1)
                if (j!=i+1 or c==i%2) and rng.random()<.05*(t%6)]
            eo=[(0,0),(2*n,1)]+[(i,c) for i in range(2*n+1) for c in (0,1)
                                  if (i,c) not in [(0,0),(2*n,1)] and rng.random()<.04*(t%5)]
            test(n,r,eh,eo,rng,stats)
        print(n,stats,flush=True)
