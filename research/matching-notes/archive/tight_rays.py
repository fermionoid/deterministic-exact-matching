"""Tight odd cut directions at full-support faces. Small exhaustive experiments."""
from cycle_span import bits,pc
from check_tree_cycle import all_pm
from itertools import combinations,product
from collections import Counter
from random import Random
def data(n,E):
    E=list(map(tuple,E))
    P=[sum(1<<e for e in M) for w,p,M in all_pm(n,[(u,v,0,0) for u,v in E])]
    W=(1<<len(E))-1
    B=0
    for M in P:B|=M
    if B!=W or not P:return
    T={}
    for S in range(1,1<<(n-1)):
        if pc(S)<3 or pc(S)%2==0 or pc(S)>n-3:continue
        R=sum(1<<i for i,(a,b) in enumerate(E) if (S>>a^S>>b)&1)
        H=sum(1<<j for j,M in enumerate(P) if pc(M&R)==1)
        B=0
        for j in bits(H):B|=P[j]
        if B==W:T[S]=R,H
    return P,T

def lam(A,B):
    return not A&B or not A&~B or not B&~A
def laminar(T,pre=()):
    S=list(pre)
    for A in T:
        if A not in pre and all(lam(A,B) for B in S):S.append(A)
    return S
def nonpath(L,S,N):
    for a,b,c in combinations(S,3):
        for R in product((0,N),repeat=3):
            x,y,z=a^R[0],b^R[1],c^R[2]
            if not (x&y|x&z|y&z):return x,y,z
def faces(P,T):
    A={(1<<len(P))-1}
    W=0
    for M in P:W|=M
    for F,H in T.values():
        for B in tuple(A):
            if B&H in A:continue
            w=0
            for j in bits(B&H):w|=P[j]
            if w==W:A.add(B&H)
    return A
def test(n,E,st,Rng):
    D=data(n,E)
    if not D:return
    P,T=D
    st['graphs']+=1
    if not T:return
    A=faces(P,T)
    st['faces']+=len(A)
    N=(1<<n)-1
    for F in A:
        L=[S for S,(r,h) in T.items() if not F&~h]
        if not L:continue
        U={sum(1<<i for i,S in enumerate(L) if not T[S][1]>>j&1) for j,M in enumerate(P) if not (F>>j)&1}
        R={u for u in U if not any(not v&~u and u!=v for v in U)}
        st['rays']+=len(R)
        for u in R:
            W=[L[i] for i in bits(u)]
            vals={tuple((pc(T[S][0]&M)-1)//2 for S in W) for j,M in enumerate(P)
               if not (F>>j)&1 and all(T[S][1]>>j&1 for i,S in enumerate(L) if not u>>i&1)}
            assert all(len(set(v))==1 for v in vals)
            st[min(v[0] for v in vals)]+=1
            for a,b,c in combinations(W,3):
                if not (lam(a,b) and lam(b,c) and lam(a,c)):continue
                Q=nonpath(L,[a,b,c],N)
                if Q:
                    print('BRANCH',n,E,F,P,L,u,Q,vals,flush=True)
                    return True
            for i in range(3):
                H=L[:]
                Rng.shuffle(H)
                K=laminar(H)
                for S in K:
                    J=[S]+[B for B in K if B&S==B and S!=B and not any(Y not in (S,B) and Y&S==Y and Y&B==B for Y in K)]
                    if len(set(W)&set(J))==1 and S not in W and not any(D&S for D in W if not D&~S):continue
                if not any(S in W for S in K):raise AssertionError
if __name__=='__main__':
    import networkx as nx
    rng=Random(1341);st=Counter()
    for n in [8,10,12,14]:
        for j in range(180 if n<=12 else 30):
            G=nx.random_regular_graph(3,n,seed=rng)
            if not nx.is_connected(G):continue
            for a,b in combinations(range(n),2):
                if rng.random()<.08:G.add_edge(a,b)
            if test(n,list(G.edges()),st,rng):quit()
        print(n,st,flush=True)
