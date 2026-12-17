"""Small-order cross-check and arbitrary-multiplicity lifting by direct cycle completions."""
from ultra_check_35_test import solve,cut
from itertools import combinations
from collections import Counter

def pairs(V):
    if not V:
        yield ()
        return
    x=min(V)
    for y in sorted(V-{x}):
        for M in pairs(V-{x,y}):yield ((x,y),)+M

def hamilton(M,s):
    N=2*len(M)
    f={}
    for x,y in M:f[x]=y;f[y]=x
    u=0
    for i in range(len(M)):
        u=f[u]
        u=(u+(1 if u%2==s else -1))%N
        if not u:return i+1==len(M)

def normal(M):
    N=2*len(M)
    return min(tuple(sorted(tuple(sorted(((s*x+r)%N,(s*y+r)%N))) for x,y in M))
               for s in (-1,1) for r in range(N))

def verify(n):
    N=2*n
    forms=set();k=0
    for M in pairs(set(range(N))):
        if min(min(y-x,N-y+x) for x,y in M)<3:continue
        if not hamilton(M,0) or not hamilton(M,1):continue
        forms.add(normal(M))
    for M in forms:
        if cut(M):continue
        k+=1
        assert solve(M)[1]
    print(n,len(forms),k,flush=True)

def lift():
    # All D' and M edges are subdivided independently into odd paths.
    chord=[(0,4),(1,9),(2,11),(3,13),(5,14),(6,10),(7,15),(8,17),(12,16)]
    core=[(i,(i+1)%18) for i in range(18)]+chord
    sets=[{0,1},{4},{5,6},{2,3,7,8}]
    parts=[]
    for S in sets:
        E={v for j in S for v in chord[j]}
        chosen={18+j for j in S}
        start=min(E);v=(start+1)%18
        while v!=start:
            if v in E:v=(v+1)%18
            else:
                chosen.add(v);v=(v+2)%18
        assert sorted(v for j in chosen for v in core[j])==list(range(18))
        parts.append(chosen)
    X=set(range(0,18,2));Z=set(range(1,18,2));Y=set(range(18,27))
    a=sum(0 in P for P in parts)
    b=sum(1 in P for P in parts)
    print('four-way completion',a,b,[sorted(P) for P in parts])
    assert a+b==3
    source=[Y]+[X]*a+[Z]*b
    assert Counter(i for P in parts for i in P)==Counter(i for P in source for i in P)
    vertices=18
    paths=[]
    for i,(x,y) in enumerate(core):
        l=2*(i%4)
        V=[x]+list(range(vertices,vertices+l))+[y]
        vertices+=l
        paths.append(list(zip(V,V[1:])))
    def expand(P):
        z=[e for j,path in enumerate(paths) for e in path[int(j not in P)::2]]
        assert sorted(u for e in z for u in e)==list(range(vertices))
        return z
    assert Counter(e for P in parts for e in expand(P))==Counter(e for P in source for e in expand(P))
    print('lift passed',vertices)
if __name__=='__main__':
    lift()
    for n in range(3,8):verify(n)
