"""Single-source directed hole flow: an explicit gap."""
from itertools import combinations,product
from collections import Counter
def trap():
    n=42
    jumps=((0,9),(8,17),(17,42))
    blocks=[(1,2),(3,2),(10,3),(13,3),(18,5),(23,5),(28,7),(35,7)]
    arcs=list(jumps)+[(i+l-1,i) for i,l in blocks]
    assert len({i for i,j in arcs})==len({j for i,j in arcs})==len(arcs)
    C=tuple((2*i+1,2*j) for i,j in arcs)
    return n,C,(0,n-21,6),(2*17,n-13,5),blocks


def audit():
    n,C,start,junction,blocks=trap()
    arcs=[(a//2,b//2) for a,b in C]
    # Edge data for exact direct matching enumeration, no row eliminations.
    choices=[[(i,1,0),(i+1,0,0)] for i in range(n)]
    for a,b in arcs:choices[a].append((b,1,1))
    spectrum=Counter()
    def enum(i,used,t,k):
        if i==n:
            spectrum[t,k]+=1
            return
        for j,d,h in choices[i]:
            if not used>>j&1:
                enum(i+1,used+ (1<<j),t+d,k+h)
    enum(0,1,0,0)
    assert spectrum[start[1:]]==0

    # Counters store a multiple of an edge vector. Check degrees, color
    # totals, exact splits and merges using integers throughout.
    def near(m,x,state):
        v,t,k=state
        assert v%2==0
        r=Counter();s=Counter();K=T=0
        for (i,j),w in x.items():
            assert 0<=w<=m
            r[i]+=w;s[j]+=w
            if j!=i+1:T+=w
            if j not in (i,i+1):
                assert (i,j) in arcs
                K+=w
        assert all(r[i]==m for i in range(n))
        assert all(s[j]==(m if 2*j!=v else 0) for j in range(n+1))
        assert (T,K)==(t*m,k*m)
    def join(weights):
        x=Counter({(i,i):4 for i in range(n) if i!=17})
        x[17,n]=4
        for (i,d),w in zip(blocks,weights):
            for j in range(i,i+d):
                x[j,j]-=w
                x[j,(j+1 if j<i+d-1 else i)]+=w
        near(4,x,junction)
        return x
    def post(x):
        v,t,k=junction
        while k:
            h=v//2
            i=h if t>h else h-1
            assert i>=0
            j,= [b for (a,b),w in x.items() if a==i and w]
            assert j!=h and x[i,j]==4
            x[i,j]=0;x[i,h]=4
            t+=int(h==i)-int(j!=i+1)
            k-=int(j not in (i,i+1))
            v=2*j
            near(4,x,(v,t,k))
        assert v==2*t
    def pre(x,route):
        v,t,k=junction
        for i,j in reversed(list(zip(route,route[1:]))):
            assert 2*j==v and x[i,i]==4
            x[i,i]=0;x[i,j]=4
            t-=int(j==i+1)
            k+=int(j!=i+1)
            v=2*i
            assert t>i
            near(4,x,(v,t,k))
        assert (v,t,k)==start
    a=join((4,4,0,0,1,1,3,3))
    b=join((0,0,4,4,3,3,1,1))
    c=join((4,0)*4)
    d=join((0,4)*4)
    assert a+b==c+d
    pre(a,[0]+list(range(9,18)))
    pre(b,list(range(9))+[17])
    post(c)
    post(d)
    print('spectrum',len(spectrum),sum(spectrum.values()),'target',spectrum[start[1:]],'junction certified')

if __name__=='__main__':audit()

