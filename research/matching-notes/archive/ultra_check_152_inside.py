"""Integer certificate for the four strict, disjoint two-edge blocks."""
from collections import Counter
E={}
def edge(x,y,c=0,b=0):
    e=tuple(sorted((x,y)))
    assert e not in E
    E[e]=c,b
    return e
X={edge(i,(i+1)%16) for i in range(1,16,2)}
Y={edge(i,i+1) for i in range(0,14,2)}|{edge(14,15,11,1)}
O=set(range(16,24))
F={edge(j,j+1) for j in range(16,24,2)}
X|=F;Y|=F
rows=[
 [(0,2,-100,0),(1,16,91,0),(17,18,0,0),(3,19,8,1)],
 [(4,19,-10,0),(18,20,0,0),(6,21,4,0),(5,22,4,0),(7,23,1,1)],
 [(8,23,-3,0),(10,22,0,1),(9,19,2,1),(18,20,0,0),(11,21,0,1)],
 [(12,14,-100,0),(13,17,99,0),(16,21,0,1),(15,20,11,1)]
]
T=[]
for row in rows:
    S=set()
    for u,v,w,b in row:
        if (u,v) in E:
            assert (u,v)==(18,20) and E[u,v]==(w,b)
        else:edge(u,v,w,b)
        S.add((u,v))
    T.append(S|{e for e in F if not any(set(e)&set(t) for t in S)})
def price(M):
    return sum(E[e][0] for e in M),sum(E[e][1] for e in M)%2
def allpm(U):
    if not U:
        yield set();return
    x=min(U)
    for e in E:
        u,v=e
        if u==x and v in U:
            for M in allpm(U-{u,v}):yield M|{e}
def cycles(M,N):
    a={}
    for x,y in M^N:a.setdefault(x,[]).append(y);a.setdefault(y,[]).append(x)
    count=0
    while a:
        s=next(iter(a));count+=1
        while s in a:
            L=a.pop(s)
            assert len(L)==2
            s=next((j for j in L if j in a),-1)
    return count
def verify():
    H=[Counter(),Counter()]
    for M in allpm(set(range(24))):
        c,b=price(M)
        H[b][c]+=1
        if M!=[X,Y][b]:assert c>11*b
    print('edges',len(E),'PM',sum(sum(h.values()) for h in H),'prices',[sorted(h.items()) for h in H])
    assert H[0][0]==H[1][11]==1
    for i in range(4):
        L=4*i;R=L+3
        S=set(range(L,R+1));U=S|O;M=T[i]
        Yloc={e for e in Y if set(e)<=U}
        assert M in list(allpm(U))
        assert price(M)[0]==price(Yloc)[0]-1 and price(M)[1]!=price(Yloc)[1]
        assert cycles(M,Yloc)==1
        assert not list(allpm(O|{L,R}))
        assert [Z for Z in allpm(U) if price(Z)[0]<price(Yloc)[0]]==[M]
        for a in [L,L+2]:
            A=list(allpm(O|{a,a+1}))
            assert all((a,a+1) in Z for Z in A)
        print(i,'old',price(Yloc),'new',price(M),'strict witnesses',len([Z for Z in allpm(U) if price(Z)[0]<price(Yloc)[0]]),'extra edges',sorted(M-F))
if __name__=='__main__':verify()
