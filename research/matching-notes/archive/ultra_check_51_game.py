"""Independent verifier of the two strict near-misses. Edge order is literal."""
def check(n,extras,price,marks):
    # n X edges, one exterior matching edge, n Y edges, extra edges.
    E=[(2*i,2*i+1) for i in range(n+1)]+[(2*i+1,(2*i+2)%(2*n)) for i in range(n)]+extras
    assert len(price)==len(E)==len({frozenset(e) for e in E})
    def pm(V):
        if not V:
            yield frozenset()
            return
        a=min(V)
        for i,(x,y) in enumerate(E):
            if a in (x,y) and x in V and y in V:
                for r in pm(V-{x,y}):yield r|{i}
    def key(R):return sum(price[i] for i in R),sum(1<<i for i in R)
    def tag(R):return len(R&marks)%2
    V=set(range(2*n+2)); R=list(pm(V))
    X=frozenset(range(n+1)); Y=frozenset(range(n,2*n+1))
    assert min(R,key=key)==X and min((r for r in R if tag(r)!=tag(X)),key=key)==Y
    assert all(key(r)[0]>key(Y)[0]*tag(r) for r in R if r not in [X,Y])
    print('n',n,'PMs',len(R),'X,Y',key(X),key(Y))
    ok=set();split=set()
    for l in range(1,n+1):
        for i in range(n):
            j=(i+l-1)%n
            P=X-{(i+a)%n for a in range(l)}|{n+1+(i+a)%n for a in range(l-1)}
            Q=min((r for r in pm(V-{2*i,2*j+1}) if tag(r)==tag(P)),key=key)
            if P!=Q:
                print('bad',i,l,sorted(P),key(P)[0],sorted(Q),key(Q)[0])
                continue
            ok.add((i,l))
            if l==1 or any((i,a) in split and ((i+a)%n,l-a) in split for a in range(1,l)):split.add((i,l))
    assert [i for i in range(n) if (i,2) in ok]==[n-1]
    assert any((i,n) in split for i in range(n))
    print('splittable length n',sorted(i for i in range(n) if (i,n) in split))
if __name__=='__main__':
    check(3,[(1,5),(2,6),(4,7),(0,4),(1,7),(3,6)],[0]*4+[5]*3+[7,-4,-4,-1,0,0],{4,9})
    check(4,[(1,5),(2,8),(4,9),(0,4),(1,9),(3,8),(0,6),(3,5)],[0]*5+[7]*4+[17,-13,-13,-9,0,0,-78,62],{5,11,15})
