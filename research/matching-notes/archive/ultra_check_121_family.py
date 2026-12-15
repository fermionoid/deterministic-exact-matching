"""Integer verification of the lifts, shortest alternating cycles and mixed derivatives."""
from collections import Counter,deque
from functools import lru_cache
from itertools import combinations,product
E={0,2,5,7,8,10,12,14,16,18,20,22,24,26,28}
pos=[0,9,18,27,9,18,27,0,0,2,3,5,6,8,9,11,13,15,16,18,19,21,22,24,26,28,29,31,32,34]
A=[0,1,12,15,14,17,16,19,18,21,5,6,20,23,2,3,22,25,24,27,26,29,28,9,7,13,8,11,10,4]
B=[1,2,15,20,19,22,21,24,23,28,3,0,6,26,25,8,29,7,27,10,9,12,11,14,13,18,17,5,4,16]

def circle(L):
    return zip(L,L[1:]+L[:1])

def length(u,v):
    return (pos[v]-pos[u]+18)%36-18

def constants():
    all_edges=set()
    nines={}
    for c,L in enumerate((A,B)):
        assert sorted(L)==list(range(30))
        steps=[]
        for u,v in circle(L):
            assert (u in E)!=(v in E)
            assert tuple(sorted((u,v))) not in all_edges
            all_edges.add(tuple(sorted((u,v))))
            w=length(u,v)
            direct=(u in E)==(c==0)
            assert 1<=(w if direct else -w)<=9
            steps.append(w)
            assert (abs(w)==9)==(max(u,v)<=6)
            if abs(w)==9:
                nines[(u,v) if direct else (v,u)]=1 if direct else -1
        assert sum(steps)==36
        print(('A','B')[c],steps,sorted(Counter(abs(v) for v in steps).items()))
    assert nines=={(0,1):1,(1,2):1,(2,3):1,(3,0):1,(0,4):-1,(4,5):-1,(5,6):1,(6,0):-1}

def build(s):
    paths=[]
    for L,cut in ((A,1),(B,2)):
        x=0
        P=[]
        for _ in range(s):
            for u,v in circle(L):
                P.append(x*30+u)
                x=(x+(pos[u]+length(u,v)-pos[v])//36)%s
        assert x==0 and sorted(P)==list(range(30*s))
        j=P.index(cut)
        assert P[j+1]%30==(12 if L==A else 15)
        paths.append(P[j+1:]+P[:j+1])
    h=30*s+1
    d=4*(4*s+2)
    r=4*d
    U,V=[],[]
    for i in range(r):
        U.append(h+2*i+1)
        if i==0: U.extend(paths[0])
        if i==d: U.append(h-1)
        U.append(h+2*i)
        V.append(h+2*((i+1)%r))
        if i==2*d: V.extend(paths[1])
        if i==3*d: V.append(h-1)
        V.append(h+2*i+1)
    D=158*s+65
    assert sorted(U)==sorted(V)==list(range(D))
    assert {tuple(sorted(e)) for e in circle(U)}.isdisjoint(tuple(sorted(e)) for e in circle(V))
    return U,V

def shortest(s,C):
    n=len(C[0])
    out=[[] for _ in range(2*n)]
    for c,L in enumerate(C):
        for u,v in circle(L):
            out[2*u+c].append(2*v+1-c)
            out[2*v+c].append(2*u+1-c)
    # Unrestricted return walks: a shortest one of minimum global length
    # cannot repeat a state internally. Then enumerate vertex-simple cycles too.
    core={30*j+r for j in range(s) for r in range(7)}
    for start in range(2*n):
        dist={start:0}
        q=deque([start])
        best=None
        while q and best is None:
            a=q.popleft()
            for b in out[a]:
                if b==start:
                    best=dist[a]+1
                    break
                if b not in dist and dist[a]+1<4*s:
                    dist[b]=dist[a]+1
                    q.append(b)
        assert best==(4*s if start//2 in core else None)
    # Each short support must be inside the core by the preceding search.
    result=[]
    for v in sorted(core):
        stack=[(2*v,(v,))]
        while stack:
            a,used=stack.pop()
            for b in out[a]:
                u=b//2
                if b==2*v:
                    assert len(used)==4*s
                    result.append(tuple(sorted(used)))
                elif len(used)<4*s and u in core and u>v and u not in used:
                    stack.append((b,used+(u,)))
    assert len(result)==len(set(result))==2**s
    return result

def pfterms(L,c):
    adj={i:{} for i in L}
    for u,v in circle(L):
        adj[u][v]=1
        adj[v][u]=-1
    @lru_cache(None)
    def terms(I):
        if not I: return [(1,())]
        u=I[0]
        ans=[]
        for j,v in enumerate(I[1:]):
            if v in adj[u]:
                for w,T in terms(I[1:j+1]+I[j+2:]):
                    ans.append((w*adj[u][v]*(-1)**j,((c,u,v),)+T))
        return ans
    return terms

def mixed(s,C,solutions):
    f,g=pfterms(C[0],1),pfterms(C[1],2)
    terms=[]
    for I in solutions:
        [(a,F)],[(b,G)]=f(I),g(I)
        expected=-1
        for j in range(s):
            block=[v%30 for v in I if v//30==j]
            assert block in [[0,1,2,3],[0,4,5,6]]
            if 4 in block:expected=-expected
        assert a*b==expected
        terms.append((a*b,tuple(sorted(tuple((0,j,j) for j in I)+F+G))))
    counts=[]
    for r in range(s):
        values=Counter()
        for sign,L in terms:
            for diff in combinations(L,r): values[diff]+=sign
        assert not any(values.values())
        counts.append(len(values))
    for example in [ {(0,30*j+1,30*j+1) for j in range(s)},
                     {(1,30*j,30*j+1) if j%2 else (0,30*j+1,30*j+1) for j in range(s)} ]:
        assert sum(sign for sign,L in terms if example<=set(L))==-1
    return counts

if __name__=='__main__':
    constants()
    for s in range(1,7):
        C=build(s)
        sol=shortest(s,C)
        print('s,D,shortest,count,derivative supports',s,len(C[0]),4*s,len(sol),
              mixed(s,C,sol) if s<=4 else 'skip')

