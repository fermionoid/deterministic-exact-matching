"""Exact verification independent of all price-search and local-table code."""
from collections import Counter
from itertools import combinations
def verify(words,g,prices,labels,merge=False,compact=False):
    n=len(words)
    ring=2*n+2*(not compact)
    V=ring+2*len(set(''.join(words).upper()))
    E={}
    def add(i,j,w=0,l=0):
        e=tuple(sorted((i,j)))
        assert 0<=e[0]<e[1]<V
        if e in E:assert merge and E[e]==(w,l)
        E[e]=(w,l)
        return e
    X={add(i,(i+1)%ring)for i in range(1,ring,2)}
    Y={add(i,i+1)for i in range(0,ring-2,2)}
    Y.add(add(ring-2,ring-1,g,1))
    F={add(i,i+1)for i in range(ring,V,2)}
    X|=F
    Y|=F
    W=iter(zip(prices,labels,strict=True))
    def price(M):
        return (sum(E[e][0] for e in M),sum(E[e][1]for e in M)%2)
    def coverage(M):
        u={x for e in M for x in e}
        assert len(u)==2*len(M)
        return u
    print('graph',V,'vertices',words)
    for i,A in enumerate(words):
        x=2*i
        L=[]
        for ch in A:
            p=ring+2*(ord(ch.upper())-65)+int(ch.islower())
            L.append(add(x,p,*next(W)))
            x=p^1
        w,b=next(W)
        if compact and i==n-1:w+=g;b^=1
        L.append(add(x,2*i+1,w,b))
        U=coverage(L)
        T=set(L)|{e for e in F if not U.intersection(e)}
        assert coverage(T)==set(range(ring,V))|{2*i,2*i+1}
        print([e+E[e] for e in L],price(T))
        b=price({(2*i,2*i+1)})
        assert price(T)[0]<b[0] and price(T)[1]!=b[1]
    assert next(W,None) is None
    adj=[[]for _ in range(V)]
    for x,y in E:adj[x].append(y);adj[y].append(x)
    def enum(U):
        if not U:yield set();return
        i=min(U,key=lambda i:sum(j in U for j in adj[i]))
        for j in adj[i]:
            if j in U:
                for M in enum(U-{i,j}):yield M|{tuple(sorted((i,j)))}
    H=[Counter(),Counter()]
    for M in enum(set(range(V))):
        assert len(coverage(M))==V
        c,b=price(M);H[b][c]+=1
        if M!=[X,Y][b]:assert c>g*b
    assert H[0][0]==H[1][g]==1
    print('edges',len(E),'PM',sum(map(lambda x:sum(x.values()),H)),[sorted(a.items()) for a in H])
if __name__=='__main__':
    verify('AB bCD dbE aec'.split(),12,[-10,-6,15,-5,-3,2,5,-1,0,0,0,-1,0,0,0],[(10377>>i)&1 for i in range(1,16)])

    for compact in [False,True]:
        verify('AB bCD dbC ac'.split(),9,[-7,0,6,-8,0,5,2,-1,0,0,0,-1,0,0],[(10377>>i)&1 for i in range(1,15)],True,compact)
