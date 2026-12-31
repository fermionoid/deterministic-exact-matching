"""Independent comparison to exhaustive supports for signed_trails.py."""
from signed_trails import *
from random import Random
from collections import Counter

def extend(basis,v):
    while v and v.bit_length() in basis:v^=basis[v.bit_length()]
    if v:basis[v.bit_length()]=v
    return bool(v)

def verify(n,E,d):
    S=sorted((cost(E,x),x) for x in range(1<<len(E)) if not boundary(E,x))
    assert S[0][0]==0
    C=set(candidates(n,E,d))
    assert C <= {x for w,x in S}
    B={}
    Ms=[sum(1<<i for i in M) for j in range(d+1) for M in combinations(range(len(E)),j)]
    for c,x in S:
        features=sum(1<<i for i,m in enumerate(Ms) if m&x==m)
        if extend(B,features):
            assert x in C,(E,d,c,x,C)
    return len(S),len(C),len(B)

def check(seed=21148,N=140):
    rng=Random(seed)
    k,count_all,count_rows,count_basis=Counter(),0,0,0
    for t in range(N):
        n=rng.randrange(1,7)
        m=rng.randrange(0,10)
        d=3 if t<5 and m<=6 else t%3
        E=[(rng.randrange(n),rng.randrange(n),rng.randrange(-8,9)) for i in range(m)]
        T=rng.randrange(1<<n)
        if t%3==0:T=0
        if t%23==7:E=[(i,j,w*(1<<140)) for i,j,w in E]
        V=[(cost(E,x),x) for x in range(1<<m) if boundary(E,x)==T]
        opt=unrestricted(n,E,T)
        if not V:
            assert opt is None
            k['no base']+=1
            continue
        assert opt[0]==min(V)[0]
        ref=opt[1]
        G=[(i,j,-w if ref>>e&1 else w) for e,(i,j,w) in enumerate(E)]
        k[len(negative_paths(n,G))]+=1
        a,b,c=verify(n,G,d)
        count_all+=a
        count_rows+=b
        count_basis+=c
        if t%11==0:
            J=rng.randrange(1<<m)
            def predicate(x):
                t=bin(x&J).count("1")
                return comb(t,d)%2
            A=solve_join(n,E,T,d,predicate)
            want=min((c for c,x in V if predicate(x)),default=None)
            assert want==(A and A[0])
    print(N,k,'support, generated, basis',count_all,count_rows,count_basis)
    for case in [[(0,0,-1)],[(0,1,-5),(1,0,2)]]:
        try:solve(2,case,2,lambda _:True)
        except ValueError:pass
        else:raise AssertionError("accepted negative cycle")
    # Two disjoint useful paths in the same tree (degree 2 is essential).
    E=[(0,1,-2),(1,2,-1),(2,3,-5),(0,1,3),(2,3,8)]
    assert solve(4,E,2,lambda x:x&24==24)==(4,29)
    print('revisit',verify(4,E,2))
    # Three required routes along distinct branches from the same negative hub.
    E=[(0,i,-1) for i in range(1,7)]+[(1,2,2),(3,4,2),(5,6,3)]
    assert solve(7,E,3,lambda x:x&448==448)==(1,511)
    print('revisit 3',verify(7,E,3))
if __name__=='__main__':check()
