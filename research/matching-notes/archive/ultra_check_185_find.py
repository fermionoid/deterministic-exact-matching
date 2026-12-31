from itertools import combinations

def pairings(seq):
    if not seq:yield ();return
    for j in range(1,len(seq)):
        for M in pairings(seq[1:j]+seq[j+1:]):yield ((seq[0],seq[j]),)+M

def mk(n):
    P=tuple((2*i,2*i+1) for i in range(n))
    Q=tuple((2*i+1,(2*i+2)%(2*n)) for i in range(n))
    for T in pairings(tuple(range(2*n))):
        yield (P,Q,T)

def view(E,i):
    n=len(E[0]);color=[{} for _ in range(3)]
    for j,es in enumerate(E):
        for k,(x,y) in enumerate(es):
            color[j][x]=(y,k);color[j][y]=(x,k)
    U=[];V=[];B=[];C=[]
    x=0
    for r in range(n):
        U.append(color[i][x][1])
        y,b=color[(i+1)%3][x];B.append(b)
        V.append(color[i][y][1])
        x,c=color[(i+2)%3][y];C.append(c)
    if len(set(B))!=n:return None
    return tuple(U),tuple(V),tuple(B),tuple(C)

def projection(V,a,b,c):
    u,v,f,g=V
    n=len(u)
    result=[]
    for A in combinations(range(n),a):
        X=[int(i in A) for i in range(n)]
        if sum(X[i] for i in u)!=a:continue
        run=0;s=[]
        for i,j in zip(u,v):
            run+=X[i]-X[j];s.append(run)
        assert run==0
        if (c-sum(s))%n:continue
        z=(c-sum(s))//n
        B=[0]*n;C=[0]*n
        for j in range(n):
            C[g[j]]=z+s[j];B[f[j]]=1-X[u[j]]-z-s[j-1]
        assert sum(B)==b
        result.append((tuple(X),tuple(B),tuple(C)))
    return result
