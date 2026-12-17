from ultra_check_153_switch import *
def net(W,rev,sgn,kappa,h=2):
    n=len(W)
    p=h*(n-1)
    seq=[{v:p*i+j for j,v in enumerate(w)} for i,w in enumerate(W)]
    adj=[]
    tag=0
    for i,j in combinations(range(n),2):
        for a in range(h):
            b=h-a-1 if rev else a
            l1=seq[i][j,a]; l0=p*i+(l1-1)%p
            r1=seq[j][i,b]; r0=p*j+(r1-1)%p
            if sgn>>a&1:r1,r0=r0,r1
            adj.extend([(l0,r0),(l1,r1)])
            if kappa>>a&1:tag^=(1<<l1)^(1<<l0)
    for i in range(n):tag^=1<<(p*i+p-1)
    return adj,tag

def pm(adj):
    m=len(adj)
    ends=[0]*m
    for i,L in enumerate(adj):
        for u in L:ends[u]|=1<<i
    def visit(A,T):
        if A==0:
            yield T;return
        b=A&-A;i=b.bit_length()-1
        if A>>(i^1)&1:yield from visit(A^b^(1<<(i^1)),T)
        for j in adj[i]:
            if A&ends[j]==ends[j]:
                yield from visit(A^ends[j],T^(1<<j))
    yield from visit((1<<m)-1,0)
def triple(E,m):
    full=(1<<m)-1
    pool=set(E)
    for i in E:
        if not (i&1):continue
        t=(full^i)&-(full^i)
        for j in E:
            if i&j or not t&j:continue
            if full^i^j in pool:return i,j,full^i^j
def typ(n):
    for T in product(merges(2),repeat=3):
        W=orders(n,T)
        if W:
            for rev,sgn,k in product(range(2),range(4),range(4)):yield T,rev,sgn,k
def check():
    left=[]
    for T,r,s,k in typ(6):
        W=orders(4,T)
        if lin(sysmat(W,r,s,k)) is not None:continue
        adj,tag=net(W,r,s,k)
        E=sorted((p for p in pm(adj) if not (p&tag).bit_count()%2),key=int.bit_count,reverse=True)
        if not triple(E,len(adj)):left.append((T,r,s,k))
    print('left at 4',len(left))
    print(Counter((s,k) for _,_,s,k in left))
    return left
if __name__=='__main__':check()
