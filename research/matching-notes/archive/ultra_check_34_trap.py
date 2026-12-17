"""Construct actual odd subdivisions. Check the two phases and the exposed local switches."""
from itertools import combinations
from collections import Counter

def run(k,p):
    q=k+p;B=2*q+1;v=24*q
    E=[(i,(i+1)%v,B) for i in range(v)]
    blocks=[]
    for i in range(4*q):
        u=6*i+int(i>=2*q)
        j=len(E)
        E.append((u,u+3,B+1 if i%(2*q)<q else 0))
        blocks.append((u,j))
    paths=[];A=[];N=v
    for x,y,a in E:
        V=[x]+list(range(N,N+2*a))+[y];N+=2*a
        path=[]
        for z,(u,w) in enumerate(zip(V,V[1:])):
            path.append(len(A));A.append((u,w,int(z%2==0 and z<2*a)))
        paths.append(path)
    assert N==52*q*B+28*q and len(A)==52*q*B+32*q
    assert len({tuple(sorted((u,w))) for u,w,_ in A})==len(A)
    side=[-1]*N
    for x in range(v):side[x]=x%2
    for path in paths:
        for e in path:
            x,y,_=A[e]
            assert side[x]>=0
            if side[y]<0:side[y]=1-side[x]
            assert side[y]+side[x]==1
    def V(ids):return {u for e in ids for u in A[e][:2]}
    def expand(M):
        selected={j for i,path in enumerate(paths) for j in path[int(i not in M)::2]}
        assert len(selected)*2==N==len(V(selected))
        assert sum(A[e][2] for e in selected)==sum(E[e][2] for e in M)
        return selected
    C={e for i in range(v) for e in paths[i]}
    groups=[]
    for u,j in blocks:
        U=V(paths[u]+paths[u+1]+paths[u+2]+paths[j])
        assert not any(U&X for X in groups)
        groups.append(U)
    assert all(sum(x in U or y in U for U in groups)<=1 for x,y,_ in A)
    phases=[set(range(i,v,2)) for i in range(2)]
    full=[expand(P) for P in phases]
    assert full[0]^full[1]==C and len(C)==24*q*(2*B+1)
    def sign(S):
        partner={}
        for e in S:
            a,b,_=A[e]
            partner[a]=b;partner[b]=a
        T=[partner[i] for i,t in enumerate(side) if t==0]
        return (-1)**sum(i>j for i,j in combinations(T,2))
    assert sign(full[0])==-sign(full[1])
    target=12*q*B
    def red(M):return sum(A[e][2] for e in M)
    # Canonical switches at both ends of each half, and p simultaneous usable switches.
    for i,P in enumerate(phases):
        assert red(full[i])==target
        for move in (0,1):
            H=blocks[(2*i+move)*q:(2*i+move+1)*q]
            delta=1 if move==0 else -B
            for u,j in H:
                assert {u,u+2}<=P
                assert red(expand((P-{u,u+2})|{u+1,j}))==target+delta
            M=P.copy()
            for t,(u,j) in enumerate(H[k:],1):
                M-= {u,u+2};M|={u+1,j}
                assert red(expand(M))==target+t*delta
            assert t==p
    # Local deletions: remove the first two interior vertices of a long chord path.
    if k>=2:
        j=blocks[0][1];e=paths[j][1];gone=V([e])
        for i,P in enumerate(phases):
            assert e in full[i] and len(V(full[i]-{e}))==N-2
            for group in (0,1):
                H=blocks[(2*i+group)*q:(2*i+group+1)*q]
                safe=[(u,j) for u,j in H if not groups[j-v]&gone]
                assert len(safe)>=p
                M=P.copy()
                for t,(u,j) in enumerate(safe[:p],1):
                    M-={u,u+2};M|={u+1,j}
                    S=expand(M)
                    assert e in S and V(S-{e})==set(range(N))-gone
                    assert red(S-{e})==target+(1 if group==0 else -B)*t
    # Independent enumeration before subdivision, all cycle matchings and chord choices.
    adj=[[] for _ in range(v)]
    for i,(x,y,a) in enumerate(E):
        adj[x].append((i,y));adj[y].append((i,x))
    def matching(U):
        if not U:
            yield frozenset();return
        x=min(U)
        for i,y in adj[x]:
            if y in U:
                for M in matching(U-{x,y}):yield M|{i}
    lines=list(matching(set(range(v))))
    assert {M for M in lines if sum(E[e][2] for e in M)==target}==set(map(frozenset,phases))
    # Rank cut: for an arbitrary integer objective, try extra pins in the base graph.
    def val(M):return sum((j*19)%31-15 for j in M)
    def c(M):return sum(E[e][2] for e in M)
    for factor in [1,-1]:
        rank=sorted({factor*c(M) for M in lines})[:p]
        agg={}
        for M in lines:
            for size in range(p):
                for pins in combinations(sorted(M),size):
                    item=(factor*c(M),-val(M))
                    old=agg.get(pins)
                    if old is None or item<old:agg[pins]=item
        for r in rank:
            assert min(h for z,h in agg.values() if z==r)==min(-val(M) for M in lines if factor*c(M)==r)
    print(k,p,'vertices',N,'edges',len(A),'r',target,'sum sign',sum(map(sign,full)),'full matchings',len(lines))
if __name__=='__main__':
    for case in [(0,1),(1,1),(0,2),(1,2),(2,1),(2,2),(1,3),(3,2)]:run(*case)
