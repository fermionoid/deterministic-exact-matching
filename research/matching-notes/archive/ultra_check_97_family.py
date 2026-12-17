"""An outerplanar subcubic counterexample. Standard library only, no input files."""
from functools import lru_cache
from itertools import combinations
from random import Random

def build(n):
    # a_j,b_j = 2j,2j+1.  Private endpoints u_i,v_i even, their mates odd.
    V=range(8*n)
    graph=[{x^1} for x in V]
    def edge(x,y):
        assert x!=y and y not in graph[x]
        graph[x].add(y)
        graph[y].add(x)
    for j in range(2*n-1):
        edge(2*j+1,2*j+2)
    U=tuple(4*n+2*i for i in range(n))
    W=tuple(6*n+2*i for i in range(n))
    for i,(u,v) in enumerate(zip(U,W)):
        edge(u^1,2*i)
        edge(u^1,2*i+1)
        edge(v^1,2*(i+n)+1)
    assert sum(map(len,graph))==2*(9*n-1)
    assert max(map(len,graph))<=3
    assert all(len(graph[x])==1 for x in U+W)
    return graph,U,W

def witness(graph,U,W,left,right):
    # Demonstrate the lower bound using disjoint F-saturated paths.
    n=len(U)
    used=set()
    def check(p):
        assert len(p)%2==0 and len(set(p))==len(p)
        assert not used.intersection(p)
        assert not set(p[1:-1]).intersection(U+W)
        for k,(u,v) in enumerate(zip(p,p[1:])):
            assert v in graph[u] and (u^1==v)==(k%2==0)
        used.update(p)
    left=sorted(left)
    assert len(right)<=1 and (len(left)+len(right))%2==0
    for i,j in zip(left[::2],left[1::2]):
        check([U[i],U[i]^1,*range(2*i,2*j+2),U[j]^1,U[j]])
    if right:
        i,j=left[-1],right[0]
        check([U[i],U[i]^1,*range(2*i,2*(n+j)+2),W[j]^1,W[j]])

def exhaustive(n):
    graph,U,W=build(n)
    adj=[sum(1<<v for v in ns) for ns in graph]
    full=(1<<len(graph))-1
    @lru_cache(None)
    def count(mask):
        if not mask:return 1
        if mask.bit_count()%2:return 0
        # Split terminal leaves first, then the spine. Count all PMs.
        a=1<<(mask.bit_length()-1)
        options=adj[a.bit_length()-1]&mask
        q=0
        while options:
            b=options&-options
            options-=b
            q+=count(mask^a^b)
        return q
    assert count(full)==1
    feasible=0
    best=[-1]*(1<<n)
    for gone in range(1<<(2*n)):
        left=[i for i in range(n) if gone>>i&1]
        right=[i for i in range(n) if gone>>(i+n)&1]
        pm=count(full^(sum(1<<(4*n+2*i)
                    for i in range(2*n) if gone>>i&1)))
        assert bool(pm)==(len(right)<=1 and gone.bit_count()%2==0)
        if pm:
            witness(graph,U,W,left,right)
            feasible+=1
            req=(gone|(gone>>n))&((1<<n)-1)
            best[req]=max(best[req],gone.bit_count())
    for group in range(1<<n):
        for i in range(n):
            if group>>i&1:
                best[group]=max(best[group],best[group^(1<<i)])
        assert best[group]==2*((group.bit_count()+1)//2)
    assert feasible==(n+1)*(1<<(n-1))
    print("m, vertices, subsets, feasible, subfamilies, max",
          n,8*n,4**n,feasible,2**n,best[-1])
    count.cache_clear()

def large(n):
    graph,U,W=build(n)
    # Right side has one more A than B for each removed v, one exit only.
    A={2*j for j in range(n,2*n)} | {v^1 for v in W}
    B={2*j+1 for j in range(n,2*n)} | set(W)
    assert len(A)==len(B)==2*n
    assert all(not graph[x]&A for x in A) and all(not graph[x]&B for x in B)
    assert {(x,y) for x in A|B for y in graph[x]-A-B}=={(2*n,2*n-1)}
    for i in range(n):
        witness(graph,U,W,[i],[i])
    rng=Random(97)
    for _ in range(100):
        g=rng.sample(range(n),rng.randint(1,n))
        witness(graph,U,W,g,[rng.choice(g)] if len(g)%2 else [])
    print("single requests and 100 group witnesses; one bridge verified",n)

if __name__=="__main__":
    for n in range(1,9):
        exhaustive(n)
    large(251)

