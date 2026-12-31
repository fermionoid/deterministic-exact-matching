"""Audit the interval certificates and compare generated edges with explicit inverses."""
from itertools import product
from collections import defaultdict

def arithmetic():
    p=(1<<61)-1
    a=4
    for _ in range(59):a=(a*a-2)%p
    assert a==0 and all((k+1)**(k+1)<(p*2**k)**2 for k in range(1,31))
    A=[16,13,35,17,35,16,17,17,17,13,13,13,13,13,17,16,16,16,17,17,16,13,17,17,13,16,13,16,16]
    assert [A.count(w) for w in (13,16,17,35)]==[9,9,9,2]
    D=1656;r=828
    starts=[];t=0
    for k,w in enumerate(A):
        starts.append(t);t+=2*w+23+int(k>=8)
    assert t==D
    n=2*D
    mate=[v^1 for v in range(n)]
    for t,w in zip(starts,A):
        if w==35:continue
        u=2*t;v=u+4*w-1
        mate[u]=v;mate[v]=u
        for z in range(u+1,v,2):mate[z]=z+1;mate[z+1]=z
    assert all(mate[mate[u]]==u and mate[u]!=u for u in range(n))
    assert sum((u^1)!=mate[u] for u in range(n))==2*r
    ways=[1]+[0]*(r//2)
    for w in A:
        for t in range(r//2,w-1,-1):ways[t]+=ways[t-w]
    assert ways[-1]==1
    print('29 blocks, starts',starts,'number of targets',ways[-1])
    b=4607;P=[(b-8**i)//7 for i in range(4)]
    assert P==[658,657,649,585]
    assert [P[k]+b for k in range(4)]==[9*P[-1],8*P[0],8*P[1],8*P[2]]
    assert 7*max(P)<b and 8*min(P)>b
    assert (200*sum(P)-6*b)//403==1196
    assert 4*1196+6*min(P)>12*max(P)-1
    possible=1
    for j in range(24):
        assert all(not(possible>>(h*b)&1) for h in range(1,4))
        possible=(possible<<P[0])|(possible<<P[1])|(possible<<P[2])|(possible<<P[3])
    print('integer checks OK')

def moves(D,Ws,r):
    n=2*D
    H=[(v+(-1 if v%2==0 else 1))%n for v in range(n)]
    R=[[H[v]] for v in range(n)]
    t=0;blocks=[]
    for w in Ws:
        l=2*t;h=l+4*w-1
        assert h<n
        R[l].append(h);R[h].append(l);blocks.append((l,h))
        t+=2*w+1
    assert t<=D
    # Enumerate physical matchings directly by the smallest remaining vertex.
    def rec(U,F,c):
        if c<0 or c>r-2:return
        if not U:
            if c==r-2 and len(F)==D-1:
                M=[-1]*n
                for i,j in F:M[i]=j;M[j]=i
                yield tuple(M)
            return
        if n-len(U)-2*len(F)>2:return
        u=min(U)
        T=U-{u}
        yield from rec(T,F,c)
        for v in R[u]+[u^1]:
            if v in T:yield from rec(T-{v},F+[(u,v)],c+(v!=u^1))
    states=set(rec(set(range(n)),[],0))
    # Modes: manuscript forward only, all red neighbors, and the filter in replay.cpp.
    adj=[defaultdict(set) for _ in range(3)]
    for P in states:
        x,y=[k for k,z in enumerate(P) if z<0]
        assert x%2!=y%2
        cut=sorted([x,y]+[v for a,b in blocks if P[a]==b for v in (a,b)])
        for v in range(n):
            if v in (x,y) or P[v] in R[v][1:]:continue
            dist=min((v-u)%n for u in cut)
            assert P[v]==(v+(1 if dist%2 else -1))%n
        for u,v in [(x,y),(y,x)]:
            for a in R[u]:
                b=P[a];M=list(P)
                def pair(i,j):M[i]=j;M[j]=i
                if b!=a^1:
                    pair(u,a);M[b]=-1
                    ok=a==H[u] or b==H[a]
                elif v==u^1:
                    pair(u,v);M[a]=M[b]=-1
                    ok=a==H[u]
                else:
                    j=v^1;w=P[j]
                    pair(u,a);pair(v,j);M[b]=M[w]=-1
                    ok=a==H[u] or w==H[j]
                T=tuple(M)
                assert T in states
                if a==H[u]:adj[0][P].add(T)
                adj[1][P].add(T)
                if ok:adj[2][P].add(T)
    for P in states:
        for Q in adj[1][P]:
            assert P in adj[1][Q]
            assert (Q in adj[2][P])==(Q in adj[0][P] or P in adj[0][Q])
    return len(states)
if __name__=="__main__":
    arithmetic()
    count=0;cases=0
    for m in range(1,4):
        for W in product((1,2),repeat=m):
            d=2*sum(W)+m+(m%2)
            for r in range(2,d+1,2):
                count+=moves(d,W,r);cases+=1
    print('small tests',cases,'states',count)

