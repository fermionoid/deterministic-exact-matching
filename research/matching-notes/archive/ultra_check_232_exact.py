"""Exact Laurent check. Multiply original polynomial by D(z)^(1+number of roads)."""
from itertools import combinations


def solutions(edges,t):
    n=2*len(edges)
    assert sorted(x for e in edges for x in e)==list(range(n))
    assert all(a<b for a,b in edges)
    for U in combinations(range(len(edges)),len(edges)-t):
        corners=sorted(x for i in U for x in edges[i])
        if any(x+1!=y for x,y in zip(corners[::2],corners[1::2])):continue
        inc=[e for i,e in enumerate(edges) if i not in U]
        sign=(-1)**sum(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(inc,2))
        yield U,tuple(corners[::2]),sign


def add(p,q,c=1):
    res=p+[0]*max(0,len(q)-len(p))
    for i,x in enumerate(q):res[i]+=c*x
    while res and res[-1]==0:res.pop()
    return res


def mul(p,q):
    if not p or not q:return []
    res=[0]*(len(p)+len(q)-1)
    for i,u in enumerate(p):
        for j,v in enumerate(q):
            res[i+j]+=u*v
    return res


def polynomial(edges,t,second=0):
    m=len(edges)
    keys=[e[second] for e in edges]
    def den(U):
        p=[1]
        for j in U:p=mul(p,[-keys[j],1])
        return p
    D=den(range(m))
    numer=[den([j for j in range(m) if j!=i]) for i in range(m)]
    used=[]
    for k in range(2*m-1):
        p=[]
        for i,(a,b) in enumerate(edges):
            if a<=k<b:p=add(p,numer[i])
        used.append(p)
    ans=[[] for _ in range(m-t+1)]
    first=[]
    for U,road,sign in solutions(edges,t):
        p=[den(U)]
        first=add(first,p[0],sign)
        for k in road:
            a=[[] for _ in range(len(p)+1)]
            for j,v in enumerate(p):
                a[j]=add(a[j],mul(v,used[k]),-1)
                a[j+1]=add(a[j+1],mul(v,D))
            p=a
        for j,v in enumerate(p):ans[j]=add(ans[j],v,sign)
    return first, ans


A=[(0,4),(1,8),(2,14),(3,12),(5,18),(6,16),(7,10),(9,13),(11,15),(17,19)]
B=[(0,5),(1,6),(2,14),(3,13),(4,12),(7,15),(8,16),(9,17),(10,19),(11,18)]
C=[(0,17),(1,16),(2,24),(3,25),(4,18),(5,19),(6,27),(7,26),(8,20),(9,21),(10,29),(11,28),(12,23),(13,22),(14,30),(15,31)]
if __name__=='__main__':
    for e,t in ((A,7),(B,8),(C,14)):
        print(e,t)
        print(list(solutions(e,t)))
        for mode in [0,1]:
            f,p=polynomial(e,t,mode)
            assert any(p)
            if e==C:
                assert f==[] and p[2]==[] and len(p[1])==33 and p[1][-1]==(4 if mode==0 else -4)
            print(mode,f,[(j,len(v)-1,v[-1]) for j,v in enumerate(p) if v])


    for g,t,x,y,idx,n,v in [(A,7,[],[2008,-224,6],2,32,-7),(B,8,[],[-138,14],1,21,7)]:
        for mode in range(2):
            f,p=polynomial(g,t,mode)
            assert f==[x,y][mode] and p[idx][n]==v
    for r in range(5,31):
        back=[*range(0,r,2),*range(1,r,2)]
        suffix=[(i,r+back.index(i)) for i in range(r)]
        e=C+[(a+32,b+32) for a,b in suffix]
        sign=next(solutions(suffix,r))[2]
        assert list(solutions(e,14+r))==[(M,R,sign*v) for M,R,v in solutions(C,14)]
    print("certificates and extensions ok")
