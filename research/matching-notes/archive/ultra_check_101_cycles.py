"""Cycle covers, split terminals, rational complementary minors, bipartite costs.
Small explicit enumeration only, all arcs have different IDs including self-loops.
"""
from random import Random
from itertools import combinations, permutations, product
from collections import Counter
R=Random(10101)

def powerset(S):
    L=sorted(S)
    for i in range(1<<len(L)):
        yield {v for j,v in enumerate(L) if i>>j&1}

def cycle_sets(n,E):
    # Assign one leaving arc or no arc, then test equality of two endpoint sets.
    out=[[] for _ in range(n)]
    for i,(u,v,c) in enumerate(E):
        out[u].append((v,c))
    def rec(u,tail,head,fee):
        if u==n:
            if tail==head:yield fee,tail
            return
        yield from rec(u+1,tail,head,fee)
        for v,c in out[u]:
            if v not in head:
                yield from rec(u+1,tail|{u},head|{v},fee+c)
    return set(rec(0,set_as_empty,set_as_empty,0))

set_as_empty=frozenset()

def paths(n,E,S,T):
    A=[[] for _ in range(n)]
    for i,(u,v,c) in enumerate(E):A[u].append((v,c))
    def rec(which,v,used,cost):
        if v in T:
            if which==len(S):yield cost
            elif S[which] not in used:
                yield from rec(which+1,S[which],used|{S[which]},cost)
        else:
            for w,c in A[v]:
                if w not in used:
                    yield from rec(which,w,used|{w},cost+c)
    return {0} if not S else set(rec(1,S[0],{S[0]},0))

def complement(n,E,S,T):
    # Exact multiaffine numerator indexed by arc bitmask; no scalar evaluation.
    rows=[v for v in range(n) if v not in T]
    cols=set(range(n))-set(S)
    opt={u:[(u,0,0)] if u in cols else [] for u in rows}
    for i,(u,v,c) in enumerate(E):
        if u in opt and v in cols:opt[u].append((v,1<<i,c))
    coeff=Counter()
    def rec(index,seen,sign,fee,used):
        if index==len(rows):
            coeff[fee,used]+=sign
            return
        for v,bit,c in opt[rows[index]]:
            if v not in seen:
                parity=sum(w>v for w in seen)+int(bool(bit))
                rec(index+1,seen|{v},(-1)**parity*sign,fee+c,used|bit)
    rec(0,set(),1,0,0)
    assert all(abs(x)==1 for x in coeff.values())
    return {c for c,mask in coeff}

def split(n,E,D,used):
    # d surviving split vertices each get an existing outgoing and a fresh incoming side.
    S=sorted(used)
    t={v:n+j for j,v in enumerate(S)}
    T=set(t.values())
    A=[(u,t.get(v,v),c) for u,v,c in E if not {u,v}&(D-used)]
    a=paths(n+len(S),A,S,T)
    b=complement(n+len(S),A,S,T)
    assert a==b,(E,D,used,a,b)
    return a

def check(n,E,D,fam):
    assert not any(c>0 and not D&U for c,U in fam)
    actual=set()
    for U in powerset(D):
        costs=split(n,E,D,U)
        expected={c for c,V in fam if V&D==U}
        assert costs==expected,(E,D,U,costs,expected)
        actual.update(costs)
    return actual

def matching(n,E):
    # all perfect matchings by column permutation (including parallel alternatives)
    table={(u,v):[] for u in range(n) for v in range(n)}
    for e,(u,v,c) in enumerate(E):table[u,v].append((e,c))
    sols=set()
    for sigma in permutations(range(n)):
        for M in product(*(table[i,j] for i,j in enumerate(sigma))):
            sols.add((sum(c for e,c in M),tuple(e for e,c in M)))
    val,M=min(sols)
    match={E[e][1]:u for u,e in enumerate(M)}
    arcs=[(u,match[v],c-E[M[u]][2]) for e,(u,v,c) in enumerate(E) if e!=M[u]]
    dist=[0]*n
    for _ in range(n-1):
        for u,v,c in arcs:dist[v]=min(dist[v],dist[u]+c)
    A=[(u,v,c+dist[u]-dist[v]) for u,v,c in arcs]
    assert all(c>=0 for _,_,c in A)
    fam=cycle_sets(n,A)
    D=min((U for U in powerset(range(n)) if all(not c or U&V for c,V in fam)),key=len)
    got=check(n,A,D,fam)
    assert got=={x-val for x,_ in sols}
    return len(D),len(got)

if __name__=="__main__":
    count=0
    for it in range(500):
        n=R.randrange(1,8)
        D=set(R.sample(range(n),R.randrange(min(4,n)+1)))
        E=[]
        for _ in range(R.randrange(1,16)):
            u,v=R.randrange(n),R.randrange(n)
            if not {u,v}&D and u//3>v//3:continue
            c=R.randrange(4) if {u,v}&D or u//3<v//3 else 0
            E.append((u,v,c))
        fam=cycle_sets(n,E)
        check(n,E,D,fam)
        count+=2**len(D)
    print("directed graphs, split tests",500,count)
    cnt=Counter()
    for it in range(250):
        n=R.randrange(1,7)
        E=[(u,u,R.randrange(2)) for u in range(n)]
        E.extend((R.randrange(n),R.randrange(n),R.randrange(2)) for _ in range(R.randrange(1,16)))
        d,w=matching(n,E)
        cnt["d=%d"%d]+=1
        cnt["splits"]+=2**d
        cnt["max costs"]=max(cnt["max costs"],w)
    print("250 bipartite instances",cnt)
    # A positive cycle spoils the numerator criterion without the hypothesis.
    E=[(0,1,0),(2,3,1),(3,2,1)]
    assert paths(4,E,[0],{1})=={0} and complement(4,E,[0],{1})=={0,2}
    # Splitting a selected vertex must preserve even a self-loop.
    assert split(1,[(0,0,2)],{0},{0})=={2}


    # Many independent two-cycles of cost two, every edge of cost one.
    for copies in range(1,6):
        A=[(u,u^1,1) for u in range(2*copies)]
        fam=cycle_sets(2*copies,A)
        assert {c for c,V in fam}==set(range(0,2*copies+1,2))
        assert min(len(U) for U in powerset(range(2*copies))
                   if all(not c or U&V for c,V in fam))==copies
