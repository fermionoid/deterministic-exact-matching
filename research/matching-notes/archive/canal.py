"""Expand one spoke of Petersen into a chain of two-vertex layers."""
from itertools import combinations
from check_tree_cycle import all_pm
from cycle_span import pc,bits
from collections import Counter

def canal(l):
    assert l>=2
    S=[(0,10,11)]+[(2*j+10,2*j+11) for j in range(1,l)]+[(5,2*l+10,2*l+11)]
    E=[(0,1),(1,2),(2,3),(3,4),(4,10),(5,7),(7,9),(9,6),(6,8),(8,S[-1][1])]
    E.extend((i,i+5) for i in range(1,5))
    for L in S:E.extend(combinations(L,2))
    for L,R in zip(S,S[1:]):E.extend((x,y) for x in L for y in R)
    N=2*l+12
    A=[set(y for L in S[:i] for y in L) for i in range(1,len(S))]
    B=[set(y for L in S[i:] for y in L) for i in range(1,len(S))]
    def cut(U):return sum(1<<i for i,(x,y) in enumerate(E) if (x in U)^(y in U))
    C=list(map(cut,A+B))
    rows=[]
    for w,p,R in all_pm(N,[(a,b,0,0) for a,b in E]):
        M=sum(1<<i for i in R)
        label=pc(M&31)%2
        t=tuple((pc(M&c)-1)//2 for c in C)
        rows.append((M,t,label))
    return N,E,C,rows,S
def check(l):
    n,E,C,T,S=canal(l)
    assert not min(min(t) for _,t,_ in T)
    A=[m for m,t,p in T if not sum(t)]
    U=[m for m,t,p in T if sum(t)==2 and t[:l]==t[l:]]
    W=A+U
    print('layers',l,'n',n,'m',len(E),'pm',len(T),'A',len(A),'U',len(U),
          'odd',Counter(sum(t) for _,t,p in T if p))
    assert sum(any(m>>j&1 for m in A) for j in range(len(E)))==len(E)
    assert min(sum(t) for _,t,p in T if p)==l
    assert all(any(sum(t)==2 and t[i]==t[l+i]==1 for _,t,p in T) for i in range(l))
    zero={}
    for m in A:zero.setdefault(m&16383,m)
    assert set(zero)=={8485,2697,330,15360,4274,1620}
    route=zero[330]&~16383
    zero[15360]=route|15360
    H={m for m,t,p in T}
    assert zero[15360] in H
    # Pick an actual common route using c at left, f at right.
    right=S[-1]
    route=next(m&~16383 for m in A if m&16383==330 and m>>14&1 and m>>E.index((right[0],right[1]))&1)
    route^=1<<14
    N0=route|sum(1<<i for i in (0,4,7,11,12))
    N1=route|sum(1<<i for i in (0,4,2,6,8))
    assert N0 in H and N1 in H
    V=[]
    for j in range(len(E)):
        d=sum(m>>j&1 for m in zero.values())
        assert d%2==0
        v=d//2
        assert v==sum(zero[k]>>j&1 for k in (8485,330,1620))+(N0>>j&1)-(N1>>j&1)
        V.append(v)
    assert sum(V[:5])%2==1
    for i in range(l):
        q=next(m for m,t,p in T if sum(t)==2 and t[i]==t[i+l]==1)
        b=[v+(q>>j&1)+sum(m>>j&1 for m in A) for j,v in enumerate(V)]
        assert sum(b[:5])%2==1
        assert sum((sum(b[j] for j in bits(c))-len(A)-4)//2 for c in C)==2
        assert all(sum(b[j] for j,e in enumerate(E) if x in e)==len(A)+4 for x in range(n))
    if l<=4:
        inc=[0]*n
        for j,(a,b) in enumerate(E):inc[a]|=1<<j;inc[b]|=1<<j
        C=0;zero=[];w=[m for m in W]
        for s in range(1,1<<(n-1)):
            C^=inc[(s&-s).bit_length()-1]
            mask=s^(s>>1)
            if pc(mask)%2==0 or pc(mask) in (1,n-1):continue
            if all(pc(m&C)==1 for m in W):zero.append(list(bits(mask)))
        print('tight',len(zero),zero[:8])
if __name__=='__main__':
    for l in (2,3,4,5):check(l)
