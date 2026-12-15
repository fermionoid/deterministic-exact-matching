"""Exhaust necessary placements on a Petersen brick. No draft imports."""
from itertools import product,combinations
from collections import Counter,defaultdict
from functools import lru_cache
def flip(v):return (v+5)%10
edge=[(j,j+5) for j in range(5)]+[(j,(j+1)%5) for j in range(5)]+[(j+5,5+(j+2)%5) for j in range(5)]
def pairs(T):return tuple(zip(T[::2],T[1::2]))
aut=[[5*((v//5)^int(r in (2,3)))+(r*(v%5)+t)%5 for v in range(10)] for r in range(1,5) for t in range(5)]
perm=[[2*((k+i)%3)+s for i in range(3) for s in (0,1)] for k in range(3)]+[[2*((k-i)%3)+1-s for i in range(3) for s in (0,1)] for k in range(3)]
assert len({tuple(a) for a in aut})==20
assert all({frozenset((a[x],a[y])) for x,y in edge}==set(map(frozenset,edge)) for a in aut)
def places():
    seen=set()
    for t in product([(i,j) for i in range(10) for j in (i,flip(i))],repeat=3):
        T=sum(t,())
        if T in seen:continue
        # A bag split by a circle X edge contains 1 or 5 terminals.
        sp=[i%5 for i,j in t if i!=j]
        if len(set(sp))<len(sp):continue
        if any(T.count(v) not in (1,5) for h in sp for v in (h,h+5)):continue
        for a in aut:
            for p in perm:seen.add(tuple(a[T[i]] for i in p))
        yield T,tuple(sp)
def mult(S):
    # standard all-ones or just one spoke and doubled pairs on the other 4 indices.
    yield (1,)*15
    for j in range(5):
        if any(i!=j for i in S):continue
        U=[int(i==j) for i in range(5)]+[1]*10
        for h in (5,10):
            m=[i for i in range(h,h+5) if all(x%5!=j for x in edge[i])]
            for a,b in combinations(m,2):
                if len(set(edge[a]+edge[b]))==4:U[a]+=1;U[b]+=1
        assert all(sum(U[e] for e in range(15) if v in edge[e])==3 for v in range(10))
        yield tuple(U)
def boundary(E,M):
    z=0
    for i,(v,w) in enumerate(E):
        if M>>i&1:z^=(1<<v)^(1<<w)
    return z
@lru_cache(None)
def masks(E):
    table=defaultdict(list)
    t=0
    for j in range(1<<len(E)):
        if j:
            a,b=edge[E[(j&-j).bit_length()-1]]
            t^=(1<<a)^(1<<b)
        table[t].append((j^(j>>1),))
    assert sum(map(len,table.values()))==1<<len(E)
    return {k:tuple(m for m, in v) for k,v in table.items()}
@lru_cache(None)
def conn(M):
    C=list(range(10))
    for i,(v,w) in enumerate(edge):
        if M>>i&1:
            a,b=C[v],C[w]
            C=[a if x==b else x for x in C]
    return C
def support(E,m):
    x=0
    while m:
        j=m&-m;x|=1<<E[j.bit_length()-1];m-=j
    return x
def config(T,sp,U,all_tests=True):
    E=tuple(i for i,r in enumerate(U) for _ in range(r-int(i in sp)))
    F=31^sum(1<<j for j in sp)
    A=T[::2];B=T[1::2]
    H=[(A[i],B[(i+1)%3]) for i in range(3)]
    O=[1023^(1<<x)^(1<<y) for x,y in H]
    table=masks(E)
    options=[]
    for i in range(3):
        L={}
        for m in table.get(O[i],()):
            y=support(E,m)
            c=conn(y|F)
            if c[A[(i+1)%3]]!=c[A[(i+2)%3]] or c[B[i]]!=c[B[(i+2)%3]]:continue
            L[m]=y
        options.append(L)
    for u in options[0]:
        for v in options[1]:
            if u&v:continue
            w=((1<<len(E))-1)^u^v
            if w not in options[2]:continue
            M=(u,v,w)
            R=[options[i][m] for i,m in enumerate(M)]
            valid=True
            for i,j in combinations(range(3),2):
                c=conn(R[i]|R[j])
                if c[H[i][0]]!=c[H[j][1]] or c[H[j][0]]!=c[H[i][1]]:valid=False
            if valid or not all_tests:yield E,M,R,F,valid
def main():
    hist=defaultdict(Counter)
    branch=set()
    for T,sp in places():
        s=tuple(sorted(Counter(T).values(),reverse=True))
        for U in mult(sp):
            h=hist[s,sum(U[:5])]
            h['tpl']+=1
            for E,M,R,F,valid in config(T,sp,U,False):
                h['paths']+=1
                if valid:
                    h['pair']+=1
                    if (s,sum(U[:5])) not in branch:
                        print('survivor',T,U,E,M)
                        branch.add((s,sum(U[:5])))
    for t,h in sorted(hist.items()):print(t,dict(h))
if __name__=='__main__':main()
