"""Exact physical edge tests, with no imports from the mainline."""
from itertools import product,combinations
from collections import Counter

def model(m,s=0):
    # Each contracted vertex i is the physical pair L_i,R_i. Identity = X.
    B=1<<s
    t=4*(m+s)-1
    k=1<<m
    a=t*k
    R=4*(B-1) if s else 1
    edges=[]
    reads={}
    if s:
        assert t%s==0
        for b in range(8):
            p=b*t//8
            e=(b+1)*t//8
            assert B-1<=e-p and e-p+B-2<=m and e-p>=s
            for j in range(B-1):
                assert (e+j)%t not in reads
                reads[(e+j)%t]=p,e,j
    for i in range(t):
        for h in range(k):
            v=k*i+h
            edges.append((v,v,int(i<R-1),0))
            red=int(i==0)
            c=0
            if s:
                red=0;c=int(i==0)
                if i in reads:
                    p,e,j=reads[i]
                    H=sum(((h>>(e+j-1-u))&1)<<(u%s) for u in range(p,e))%B
                    red=int(j<H)
            for bit in (0,1):
                w=k*((i+1)%t)+(2*h+bit)%k
                edges.append((v,w,red,c))
    edges +=[(a,a,1,int(bool(s))),(a+1,a+1,0,0),(a,a+1,0,0),(a+1,a,0,0)]
    return t,a+2,k,edges,(R-1)*k+1,int(bool(s))

def brute(n,E,r,best):
    # All PM with the desired red count and c <= cost(X), by ordinary exact cover.
    assert len({(i,j)for i,j,w,c in E})==len(E)
    g=[[] for i in range(2*n)]
    for z,(i,j,w,c) in enumerate(E):
        g[i].append(z);g[n+j].append(z)
    out=set()
    def go(a,b,r,c,y):
        if r<0 or r>a.bit_count() or c<0:return
        if not a:
            assert c==0 and not b
            out.add(y)
            return
        few=None
        for v in range(2*n):
            if v<n and not a>>v&1:continue
            if v>=n and not b>>(v-n)&1:continue
            cand=[]
            for z in g[v]:
                i,j,w,l=E[z]
                if a>>i&1 and b>>j&1 and w<=r and l<=c:cand.append(z)
            if not cand:return
            if few is None or len(few)>len(cand):few=cand
            if len(few)==1:break
        for z in few:
            i,j,w,l=E[z]
            go(a^(1<<i),b^(1<<j),r-w,c-l,y|(1<<z))
    go((1<<n)-1,(1<<n)-1,r,best,0)
    return out

def components(diff,E,n):
    D={}
    while diff:
        i,j,_,_=E[(diff&-diff).bit_length()-1];diff&=diff-1
        D.setdefault(i,[]).append(n+j)
        D.setdefault(n+j,[]).append(i)
    assert all(len(v)==2 for v in D.values())
    c=0
    while D:
        stack=[next(iter(D))];c+=1
        while stack:stack.extend(D.pop(stack.pop(),[]))
    return c

def check(m,s):
    t,n,k,E,r,c=model(m,s)
    a=n-2
    X=sum(1<<z for z,(i,j,w,h) in enumerate(E) if i==j)
    actual=brute(n,E,r,c)
    wanted={X}
    pos={(i,j):z for z,(i,j,w,l) in enumerate(E)}
    for b in product(range(2),repeat=t):
        if s:
            total=sum(sum(b[u]<<(u%s) for u in range(v*t//8,(v+1)*t//8))%(1<<s) for v in range(8))
            if total!=4*((1<<s)-1):continue
        nodes=[k*i+sum(b[(i-1-j)%t]<<j for j in range(m)) for i in range(t)]
        Y=X
        for route in (nodes,[a,a+1]):
            for i,j in zip(route,route[1:]+route[:1]):
                Y^=1<<pos[i,i]
                Y|=1<<pos[i,j]
        wanted.add(Y)
    assert wanted==actual
    d=min((u^v).bit_count()for u,v in combinations(actual,2))
    mins=Counter(components(u^v,E,n)for u,v in combinations(actual,2) if (u^v).bit_count()==d)
    near=Counter(((X^v).bit_count(),components(X^v,E,n)) for v in actual if X!=v)
    assert d==4*(m+s)+2 and set(mins)=={1} and set(near)=={(2*t+4,2)}
    assert 2*t+4<2*d
    print('m,s,t,N,r,c,|F|,d',m,s,t,2*n+len(E),r,c,len(actual),d,'minimum',mins,'X',near)

def hub(q):
    # Three private length-3 routes between successive anchors in directed notation.
    n=3+6*q
    E=[(i,i,0,0)for i in range(n)]
    for i in range(3):
        for j in range(q):
            a=3+2*(q*i+j)
            E.extend([(i,a,0,0),(a,a+1,0,0),(a+1,(i+1)%3,0,0)])
    X=(1<<n)-1
    F=brute(n,E,0,0)
    assert len(F)==1+q**3
    d=min((u^v).bit_count() for u,v in combinations(F,2))
    assert d==10 and all((X^v).bit_count()==18 and components(X^v,E,n)==1 for v in F if v!=X)
    print('hub',q,2*n+len(E),len(F),d)
if __name__=='__main__':
    for m,s in ((1,0),(2,0),(2,1)):check(m,s)
    for q in (2,3,5):hub(q)

