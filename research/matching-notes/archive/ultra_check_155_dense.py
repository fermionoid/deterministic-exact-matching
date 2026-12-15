"""Dense adjacent layers. Signed integers for plus/minus, all one-based."""

def instance(q):
    assert q>=2
    h=3*q+1;L=4*(q+2);M=2*h*L
    def p(j):return h+1+(j%M)
    blocks=[list(range(1,q+1)),list(range(q+1,2*q+1)),list(range(2*q+1,h+1))]
    succ={i:C[(r+1)%len(C)]for C in blocks for r,i in enumerate(C)}
    A=[];B=[]
    for j in reversed(range(M)):
        A.append(p(j))
        if j%L==0 and j<h*L:
            i=j//L+1;A.extend([-i,i])
        A.append(-p(j))
    for j in range(M):
        B.extend([p(j+1),-p(j)])
        if j%L==0 and j>=h*L:
            i=j//L-h+1;B.extend([succ[i],-i])
    return A,B,blocks

def validate(q):
    A,B,blocks=instance(q);m=len(A)//2
    D={u:[] for u in A}
    for T,inv in [(A,1),(B,-1)]:
        assert sorted(T[::2])==list(range(1,m+1))
        assert sorted(T[1::2])==list(range(-m,0))
        for x,y in zip(T,T[1:]):
            if x*inv<0:x,y=y,x
            D[x].append(y)
    cycles=[]
    rev={u:[] for u in D}
    for u,vs in D.items():
        for v in vs:rev[v].append(u)
    def key(v):return abs(v),v
    def dfs(s,path):
        x=path[-1]
        for y in D[x]:
            if y==s:
                cycles.append(tuple(path))
            elif y not in path and key(y)>=key(s) and len(path)+dist.get(y,2*q+3)<=2*(q+1):
                dfs(s,path+[y])
    for i in D:
        Q=[i];dist={i:0}
        for y in Q:
            if dist[y]==2*q+1:break
            for x in rev[y]:
                if x not in dist and key(x)>=key(i):
                    dist[x]=1+dist[y];Q.append(x)
        dfs(i,[i])
    expected={frozenset(c) for c in blocks}
    assert len(cycles)==3
    assert {frozenset(x for x in C if x>0) for C in cycles}==expected
    for c in blocks:
        for T in (A,B):
            W=[v for v in T if abs(v) not in c]
            assert all(v*(-1)**i>0 for i,v in enumerate(W))
    print('q,m,short half-lengths,layer sizes',q,m,sorted(len(C)//2 for C in cycles),(1,2))
if __name__=='__main__':
    for q in range(2,7):validate(q)
