"""Differential checks. This script needs the same NetworkX as hole_width.py."""
from itertools import combinations, product
from functools import lru_cache
from random import Random
from collections import Counter
from hole_width import Width,filter_cost
from ultra_check_263_width import oracle,bits

rng=Random(264)
F=[(),(0,),(1,),(0,1)]
stats=Counter()
events=Counter()

def instance(n,E,L,mode='test',shift=None,brute=False):
    adj,pm=oracle(n,E)
    full=(1<<n)-1
    S={i:list(bits(pm(full^(1<<i)))) for i in range(n)}
    D={i for i,V in S.items() if V}
    if not D or len(D|{j for i in D for j,c in adj[i]})<n:
        try:
            Width(n,E,L,shift)
        except ValueError:
            stats['invalid covered hypothesis']+=1
            return
        assert False,(E,L)
    W=Width(n,E,L,shift)
    T={v+d for i in D for v in S[i] for d in L[i]}
    assert W.D==D
    def K(p):
        res=0
        for i in D:
            g=[p[j]+c for j,c in adj[i]]
            if not g:continue
            a,b=min(g),max(g)
            if not L[i]:res+=b-a
            else:
                alpha,beta=min(L[i]),max(L[i])+1
                res+=max(b,beta)-min(a,alpha)-(beta-alpha)
        return res
    assert W.K==K(W.p)
    if brute and shift is None:
        # Existence of a minimizing vector confirmed by W.p. Test separately
        # the whole box [-3,4]^n for n=3, and [-1,2]^n for n=5.
        r=range(-3,5) if n<=3 else range(-1,3)
        test=min(K(p) for p in product(r,repeat=n))
        assert test>=W.K
        stats['p check']+=1
        if test==W.K:stats['box equality']+=1
    A=W.solve(exhaust=True)
    assert set(A)==T,(E,L,S,W.p,A)
    for t,(x,d,M) in A.items():
        assert set(i for e in M for i in E[e][:2])==set(range(n))-{x}
        assert d in L[x] and len(M)==n//2 and sum(E[e][2] for e in M)+d==t
    if T:assert max(T)-min(T)+1-len(T)<=W.K
    events.update(W.count)
    stats[mode]+=1
    if shift is None:stats['auto shift nonzero']+=int(any(W.p))
    if any(len(x)>1 for v in D for x in W.gr[v].values()):stats['multiple edges in a group']+=1

def random_graph(n,p):
    E=[]
    for v,w in combinations(range(n),2):
        if rng.random()<p:
            E.append((v,w,rng.randrange(2)))
            if rng.random()<.18:E.append((w,v,rng.randrange(2)))
    rng.shuffle(E)
    return E

def trails():
    # Several nontrivial blocks visible after deletion of a common hub.
    for count in (2,3):
        n=1+4*count
        E=[]
        for i in range(count):
            x=4*i+1
            E.extend([(0,x,0),(x,x+1,0),(x+1,x+2,1),(x+2,x+3,0),(x+3,x,1)])
        instance(n,E,[(0,)]*n,'many holes')
        instance(n,E,[(0,1)]*n,'many holes',[0]*n)
    for u,d in product((0,1),repeat=2):
        E=[(0,1,u),(1,2,d),(2,3,0),(3,4,0),(4,5,1),(5,6,0),(6,3,1)]
        instance(7,E,[(0,)]*7,'outside prefix',[0]*7)
    for fee in F:instance(1,[],[fee],'singleton')
    for n in (5,7,9):
        for i in range(3):
            E=[(j,(j+1)%n,j%2) for j in range(n)]
            instance(n,E,[F[(i+j)%4] for j in range(n)],'large shift',
                     [(-1)**j*(10**60+j) for j in range(n)])
    # Connected allowed block with additional forbidden-in-PM internal edges.
    E=[(0,1,0),(1,2,0),(2,3,1),(3,4,0),(4,1,1),(1,3,1),(2,1,0)]
    instance(5,E,[(0,)]*5,'internal unallowed')
    print("special",stats,events,flush=True)

def backwards():
    c=0
    for n in (0,2,4,6):
        for i in range(14):
            E=random_graph(n,.66)
            if i%2==0:E=[e for e in E if (e[0]<n//2)!=(e[1]<n//2)]
            S=set(bits(oracle(n,E)[1]((1<<n)-1)))
            for r in range(n//2+1):
                B=[x for x in range(r+1) if rng.randrange(2)]
                A=filter_cost(n,E,r,B,bip_side=(range(n//2) if i%2==0 else None))
                Z={x for x in S if x<=r}-set(B)
                assert (A is not None)==bool(Z)
                if A is not None:
                    z,M=A
                    assert z in Z and len(M)==n//2 and {v for e in M for v in E[e][:2]}==set(range(n))
                    assert z==sum(E[e][2] for e in M)
                c+=1
    print("filter_cost",c,flush=True)

if __name__=='__main__':
    trails()
    for w in product(range(4),repeat=3):
        E=[(i,j,k) for (i,j),u in zip(combinations(range(3),2),w) for k in bits(u)]
        for L in product(F,repeat=3):
            instance(3,E,L,'n=3',brute=True)
    print('small',stats,events,flush=True)
    for n in (5,7,9):
        for rep in range(120):
            E=random_graph(n,rng.uniform(.25,.73))
            L=[rng.choice(F) for i in range(n)]
            instance(n,E,L,'random',brute=(n==5))
            if rep%10==0:
                instance(n,E,L,'negative shifts',[rng.randrange(-1,3) for i in range(n)])
    print('total',stats,events,flush=True)
    backwards()
