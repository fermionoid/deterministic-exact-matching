"""Independent round 209 verification, Python 3, no dependencies."""
from itertools import combinations

B11=(0,1,2,4,6,3,8,5,10,7,9)
B13=(0,6,8,4,11,3,9,2,12,1,10,5,7)
def edges(P):
    return {tuple(sorted([x,y])) for x,y in zip(P,P[1:]+P[:1])}
def gaps(P,selected,neg):
    I=[i for i,x in enumerate(P) if x in selected]
    R=[]
    for i,j in zip(I,I[1:]+I[:1]):
        gap=(j-i)%len(P) or len(P)
        assert (gap%2==1)==((P[i] in neg)==(P[j] in neg))
        R.append(gap)
    return R
def plus(P,S):
    I=[j for j,x in enumerate(P) if x in S]
    return all(((j-i)%len(P) or len(P))%2 for i,j in zip(I,I[1:]+I[:1]))
def brute(B,k,omit,x):
    n=len(B); A=tuple(range(n));S=set(A)-set(omit)
    assert x in S and len(S)==k+2
    print("D",n,"A/B signed gaps",gaps(A,S,{x}),gaps(B,S,{x}))
    a=[set(T) for T in combinations(A,k) if plus(A,T)]
    b=[T for T in a if plus(B,T)]
    print('common edges',sorted(edges(A)&edges(B)),'A alone',len(a),'both',len(b))
    assert not b

def walk(n,E):
    assert len(E)==n
    G=[[] for _ in range(n)]
    for x,y in E:
        G[x].append(y);G[y].append(x)
    assert all(len(a)==2 for a in G)
    P=[0,min(G[0])]
    while True:
        u,v=P[-2:]
        w=next(b for b in G[v] if b!=u)
        if w==0:break
        assert len(P)<n
        P.append(w)
    assert sorted(P)==list(range(n)) and edges(P)==E
    return tuple(P)

def no_odd_short(A,B,limit):
    # Find a simple alternating cycle of length 2 mod 4, at most limit.
    # The least vertex may be its start, with the first edge of color A.
    n=len(A)
    assert not edges(A)&edges(B)
    steps=[]
    for P in (A,B):
        g=[[] for _ in P]
        for u,v in edges(P):g[u].append(v);g[v].append(u)
        steps.append(g)
    def extend(start,path,used):
        i=path[-1];l=len(path)
        for t in steps[(l-1)%2][i]:
            if t==start and l%4==2:
                raise AssertionError(path)
            if l<limit and t>start and t not in used:
                path.append(t);used.add(t)
                extend(start,path,used)
                used.remove(t);path.pop()
    for start in range(n):extend(start,[start],{start})

def lift(q):
    def cycle(P,cut):
        E=set()
        for j in range(q):
            for x,y in zip(P,P[1:]+P[:1]):
                z=(j+int((x,y)==cut))%q
                E.add(tuple(sorted((13*j+x,13*z+y))))
        return walk(q*13,E)
    return cycle(tuple(range(13)),(4,5)),cycle(B13,(8,4))

def central(d):
    assert d>=3 and d%2
    # x=0, u_j=4j+1, v_j=4j+2, w_j=4j+3, z_j=4j+4.
    L=d-1
    u,v,w,z=([4*j+i for j in range(d)] for i in range(1,5))
    E=[set(),set()]
    def add(c,a,b):
        e=tuple(sorted([a,b]))
        assert e not in E[0]|E[1] and a!=b
        E[c].add(e)
    add(0,0,u[0]);add(0,0,v[0]);add(1,u[0],v[0])
    add(1,0,w[0]);add(1,0,z[0]);add(0,w[0],z[0])
    for a,b in [(u,v),(w,z)]:
        for j in range(L):
            add(0,a[j],a[j+1]);add(0,b[j],b[j+1])
            add(1,a[j],b[j+1]);add(1,b[j],a[j+1])
    add(0,u[L],z[L]);add(0,v[L],w[L])
    add(1,u[L],w[L]);add(1,v[L],z[L])
    n=4*d+1
    return walk(n,E[0]),walk(n,E[1])

def bad_set(d):
    return {3,4}|{4*j+i for j in range(d-2) for i in [1,2]}

def check(A,B,omit,limit,exhaustive):
    assert len(A)%2 and len(A)==len(B)
    assert not edges(A)&edges(B)
    S=set(A)-set(omit)
    assert 0 in S and len(S)-2==len(A)-limit
    gaps(A,S,{0});gaps(B,S,{0})
    if exhaustive:no_odd_short(A,B,limit)

if __name__=='__main__':
    brute(B11,7,[0,2],1);brute(B13,7,[1,6,7,12],0)
    core=edges(tuple(range(13)))|edges(B13)
    for u,v in ((4,5),(8,4)):
        assert all(not {tuple(sorted((u,t))),tuple(sorted((v,t)))}<=core for t in range(13))
    for q in (1,3,5,7,17):
        check(*lift(q),[1,6,7,12],6,True)
    print("lifted orders verified")
    for d in [3,5,7,9,11,13,15,21,31,51,101,201]:
        A,B=central(d)
        for q in range(3,d+1,2):
            check(A,B,bad_set(q),2*q,d<=11 and q==d)
        if d<=5:
            brute_result=sum(plus(A,S) and plus(B,S) for S in combinations(A,2*d+1))
            assert brute_result==0
        print('central',d,'D',len(A),'k',2*d+1,'short-cycle DFS',d<=11)
        if d==3:print('A',A,'B',B)
