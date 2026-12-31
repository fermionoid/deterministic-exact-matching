"""Check spectra by a frontier enumeration of unrestricted perfect matchings."""
from collections import defaultdict,Counter
from itertools import combinations,product
from random import Random
from singletons_reduction import reduce_graph


def truth(n,E):
    g=[[] for _ in range(n)]
    for i,(v,w,r) in enumerate(E):
        g[v].append((w,r,i))
        g[w].append((v,r,i))
    def gen(mask):
        if not mask:
            yield 0,0
            return
        x=mask&-mask
        for w,r,i in g[x.bit_length()-1]:
            if mask>>w&1:
                for a,b in gen(mask^x^1<<w):
                    yield a+r,b|1<<i
    return Counter(gen((1<<n)-1))


def spectrum(n,E,d,markers):
    adj=[[] for _ in range(n)]
    marker={e:1<<i for i,e in enumerate(markers)}
    for i,(v,w,r) in enumerate(E):
        if v>w:
            w,v=v,w
        adj[v].append((1<<w,r,marker.get(i,0),i))
    states={0:{(0,0):1}}
    for v in range(n):
        nxt=defaultdict(lambda:defaultdict(int))
        bit=1<<v
        for s,table in states.items():
            if s&bit:
                tgt=nxt[s^bit]
                for pair,z in table.items():
                    tgt[pair]+=z
                continue
            for q,r,mark,i in adj[v]:
                if q&s: continue
                tgt=nxt[s|q]
                for (a,b),z in table.items():
                    # Retain the exact weight at 0 and 1, reachability in the
                    # middle and projected edge sets throughout the upper band.
                    val=a+r
                    if d is None:
                        key=(val,b|mark)
                    else:
                        key=(val,(b|(1<<i if r else 0)) if val<=1 else 0)
                    tgt[key]+=z
        states=nxt
    return states.get(0,{})


def graphcheck(n,E,c,deg):
    D=Counter(i for u,v,w in E for i in (u,v))
    assert max(D.values())<=deg
    assert len({(min(i,j),max(i,j)) for i,j,r in E})==len(E)
    R=[i for u,v,w in E if w for i in (u,v)]
    assert len(R)==len(set(R)) and all(D[i]==2 for i in R)
    # Peeling the forced blue matches.
    G=[set() for _ in range(n)]
    for u,v,w in E:
        if c is not None:
            assert c[u]!=c[v]
        if not w:
            G[u].add(v)
            G[v].add(u)
    q=[i for i,row in enumerate(G) if len(row)==1]
    match={}
    while q:
        i=q.pop()
        if not G[i]: continue
        j=next(iter(G[i]))
        match[i]=j
        match[j]=i
        for x in tuple(G[j]):
            G[x].remove(j)
            if len(G[x])==1:
                q.append(x)
        G[j].clear()
    assert len(match)==n
    blue=set(frozenset((i,j)) for i,j,w in E if not w)
    for i,j,r in E:
        if r:
            a,b=match[i],match[j]
            assert any(frozenset((a,u)) in blue and frozenset((match[u],b)) in blue
                       for u in set(match)-{a,b,i,j})
    if c is not None:
        reach=set()
        for u,v,r in E:
            if not r and match[u]!=v:
                if c[u]: u,v=v,u
                reach.add((u,match[v]))
        S={u for u in match if not c[u]}
        for _ in range(6 if deg==3 else 3):
            S={j for i,j in reach if i in S}
        assert not S


def check(n,E,c=None):
    targets=truth(n,E)
    if not targets:
        return 0
    d=sum(r for u,v,r in E)
    for split in (False,True):
        m,F,z,M,b=reduce_graph(n,E,c,split)
        graphcheck(m,F,b,3 if split else 5)
        low=spectrum(m,F,d,M)
        assert low[0,0]==1
        assert all(low.get((1,1<<i))==1 for i,(_,_,r) in enumerate(F) if r)
        assert {v for v,_ in low}.issuperset(range(z//2+d+1))
        high=spectrum(m,F,None,M)
        obs=Counter({(a-z,i):v for (a,i),v in high.items() if a>=z})
        if obs!=targets:
            raise ValueError((E,split,targets,obs))
    return m


if __name__=='__main__':
    tests=[]
    for t in range(1,4):
        for w in product((0,1),repeat=t):
            tests.append((2,[(0,1,r) for r in w],[0,1]))
    for w in product((-1,0,1),repeat=4):
        E=[(i//2,i%2+2,r) for i,r in enumerate(w) if r>=0]
        tests.append((4,E,[0,0,1,1]))
    for w in product((0,1),repeat=4):
        E=[(0,1,w[0]),(1,2,w[1]),(2,3,w[2]),(0,2,w[3])]
        tests.append((4,E,None))
    rng=Random(76)
    for _ in range(16):
        n=rng.choice([4,6])
        edges=[(i,i+1) for i in range(0,n,2)]
        edges.extend(rng.sample(list(combinations(range(n),2)),rng.choice([1,2])))
        tests.append((n,[(i,j,rng.randrange(2)) for i,j in edges],None))
    count=maximum=0
    for i,(n,E,s) in enumerate(tests):
        q=check(n,E,s)
        if q:
            count+=1
            maximum=max(maximum,q)
        if i%20==0:
            print(i,count,maximum,flush=True)
    print('inputs, graphs, largest order',count,2*count,maximum)
