"""Pure Python checks. Run python3.11 -B ultra_check_185_verify.py."""
from itertools import combinations_with_replacement,product
from collections import defaultdict,Counter
from ultra_check_185_find import view,projection,mk

def graph(T):
    n=len(T)
    E=next(mk(n))[:2]+(tuple(T),)
    for p in E:assert sorted(sum(p,()))==list(range(2*n))
    for i in range(3):assert view(E,i) is not None
    return E

def pm(E):
    """Use only physical incidence, no prefix sums."""
    n=len(E[0]);adj=[[] for _ in range(2*n)]
    for j,(u,v) in enumerate(sum(E,())):
        adj[u].append((v,j));adj[v].append((u,j))
    def visit(S,x):
        if not S:yield x;return
        u=(S&-S).bit_length()-1
        for v,j in adj[u]:
            if (S>>v)&1:yield from visit(S^(1<<u)^(1<<v),x|(1<<j))
    return list(visit((1<<(2*n))-1,0))

def mask(seq):return sum(t<<i for i,t in enumerate(seq))
def pieces(x,n):return tuple(x>>(j*n)&((1<<n)-1) for j in range(3))
def sizes(x,n):return tuple(y.bit_count() for y in pieces(x,n))
def proj(E,z):
    n=sum(z)
    out=[]
    for i in range(3):
        V=view(E,i)
        A=projection(V,*z[i:],*z[:i])
        for X,Y,Z in A:
            L=[0]*(2*n)
            for edges,vals in zip(E[i:]+E[:i],(X,Y,Z)):
                for (v,w),t in zip(edges,vals):L[v]+=t;L[w]+=t
            assert L==[1]*(2*n) and tuple(map(sum,(X,Y,Z)))==z[i:]+z[:i]
            assert min(Y+Z)<0
        out.append({mask(X) for X,Y,Z in A})
    return out

def allpairs(E,z,detail=False):
    n=sum(z);full=(1<<(3*n))-1
    M=pm(E);P=proj(E,z);assert all(P)
    groups=defaultdict(list)
    for x in M:
        w=sizes(x,n)
        assert w!=z
        groups[w].append(x)
    def split(u,v,S):
        # With equality of integer vector sums, intersection and union are fixed.
        same=u&v;diff=u^v
        if diff.bit_count()%2:return False
        for r in S:
            if r&~diff==same and (r^diff) in S:return True
        return False
    count=[0,0];allow=[0,0]
    for x in M:
        t=tuple(2*i-j for i,j in zip(z,sizes(x,n)))
        for y in groups.get(t,[]):
            if x>=y:continue
            count[0]+=1;allow[0]|=x&y
            if all(split(a,b,S) for a,b,S in zip(pieces(x,n),pieces(y,n),P)):
                count[1]+=1;allow[1]|=x&y
    if detail:
        print(n,z,'ordinary PM',len(M),'projection sizes',list(map(len,P)),
              'two-PM witnesses (plain/strong)',count,'edges with bit 1',list(map(int.bit_count,allow)))
    return [v==full for v in allow]

small=((0,2),(1,4),(3,6),(5,9),(7,13),(8,11),(10,12))
bip9=((0,3),(1,4),(2,7),(5,10),(6,17),(8,13),(9,16),(11,14),(12,15))
non9=((0,2),(1,9),(3,6),(4,12),(5,16),(7,14),(8,17),(10,15),(11,13))
bip11=((0,17),(1,6),(2,19),(3,16),(4,13),(5,18),(7,10),(8,11),(9,20),(12,15),(14,21))
big=((0,24),(1,32),(2,23),(3,19),(4,22),(5,31),(6,14),(7,9),(8,17),(10,27),(11,29),(12,35),(13,30),(15,18),(16,25),(20,36),(21,34),(26,33),(28,37))
if __name__=='__main__':
    for T,z in [(small,(2,3,2)),(bip9,(3,3,3)),(non9,(3,3,3)),(bip11,(3,4,4)),(big,(6,6,7))]:
        E=graph(T)
        r=allpairs(E,z,True)
        if T not in [small,bip9]:
            assert all(len({x>>j&1 for x in S})==2 for S in proj(E,z) for j in range(sum(z)))
        if T==non9:
            ones=0
            for h in combinations_with_replacement(pm(E),4):
                if tuple(map(sum, zip(*(sizes(m,9) for m in h))))==(12,12,12):
                    ones|=h[0]&h[1]&h[2]&h[3]
            assert ones==(1<<27)-1
        if T==bip11 or T==bip9:assert r[0]
        if T==big:assert r[1]
