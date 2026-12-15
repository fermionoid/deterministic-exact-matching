from itertools import combinations,product,permutations
from collections import Counter
def graph(n,d=-1,rev=0,sign=0):
    # each track has n-1 occurrences of outside pairs, n-2 inner pairs
    m=n-1
    L=2*n*m
    ext={ij:L+2*h for h,ij in enumerate(combinations(range(n),2))}
    X=[(2*j+1,(2*j+2)%L) for j in range(n*m)]+[(v,v+1) for v in ext.values()]
    Y=[(2*j,2*j+1) for j in range(n*m)]
    P=[]
    for i in range(n):
        start=2*m*i
        end=start+2*m-1
        Q=[start]
        for h in range(1,n):
            j=(i+d*h)%n if isinstance(d,int) else d[i][h-1]
            a=ext[tuple(sorted((i,j)))]
            Q+=([a,a+1] if i<j else [a+1,a])
            if h<n-1:
                r=(rev[i][h-1] if type(rev)==list else rev[h-1] if type(rev)==tuple else m-h if rev else h)
                x=start+2*r-1
                Q+=([x+1,x] if (sign if isinstance(sign,int) else sign[i])>>(h-1)&1 else [x,x+1])
        Q.append(end)
        P.append(list(zip(Q[::2],Q[1::2])))
    return X,Y,P
def data(n,d=-1,rev=0,sign=0):
    X,Y,P=graph(n,d,rev,sign)
    m=len(Y)
    F=X+Y+sum(P,[])
    assert len(set(tuple(sorted(x))for x in F))==len(F)
    base=len(X)+len(Y)
    adj=[[] for _ in range(2*len(X))]
    for h,(x,y) in enumerate(F):
        adj[x].append((y,h))
        adj[y].append((x,h))
    def visit(s,t):
        if not s:yield t;return
        i=(s&-s).bit_length()-1
        for j,h in adj[i]:
            if s>>j&1:yield from visit(s^(1<<i)^(1<<j),t|(1<<h))
    R=[(s>>(base-1)) for s in visit((1<<len(adj))-1,0)]
    return R
if __name__=='__main__':
    for n in range(3,6):
        for rev in [0,1]:
            for sign in [0,(1<<(n-2))-1]:
                R=data(n,-1,rev,sign)
                print(n,rev,sign,len(R),Counter((s&1,(s>>1).bit_count()) for s in R),flush=True)

