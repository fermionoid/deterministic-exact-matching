"""Two triangles, a single shifted path, and an exact half-integral false positive.
Check every controller using sparse deviations from the shifted baseline matching.
"""
from collections import Counter
from itertools import product

def build(R=30):
    A=[];B=[];C=[];gs=[];segs=[];n=0
    for u in range(6):
        A.append(n);B.append(n+1);C.append(n+2);n+=3
        size=(2*R+1 if u!=5 else R+2)
        gs.append(list(range(n,n+size)))
        segs.append(gs[-1][:R])
        if u!=5:segs.append(gs[-1][R:2*R])
        n+=size
    real={}
    bits=(1,1,1,1,1,0)
    for u in range(6):
        for shift in (1,-1):
            v=u//3*3+(u+shift)%3
            s=C[u] if bits[u]==int(shift>0) else B[u]
            t=A[v] if bits[v]==int(shift>0) else B[v]
            real[u,v]=(s,t)
    last=gs[-1][-1]
    pairs=sorted((i,(j-1)%n) for i,j in real.values())
    pairs.sort(key=lambda a:a[1]==last)
    p=[last-1]
    for j,pair in enumerate(pairs):
        p.extend(pair)
        if j<11:p.extend(segs[j])
    assert sorted(p)==list(range(n)) and p[-1]==p[0]+1
    E={(x,(y+1)%n) for x,y in zip(p,p[1:])}
    assert all(i!=j and (i+1)%n!=j for i,j in E)
    assert E.issuperset(real.values())
    return n,p,E,A,real

def shortcycles(n,E,k):
    adj=[[(i+1)%n] for i in range(n)]
    for i,j in E:adj[i].append(j)
    cycles=[]
    for v in range(n):
        def step(path):
            for i in adj[path[-1]]:
                if i==v:cycles.append(path)
                elif len(path)<k and i>v and i not in path:
                    step(path+[i])
        step([v])
    return cycles

def sizes(cycles):
    S={0}
    def rec(i,taken):
        for r in range(i,len(cycles)):
            if not taken.intersection(cycles[r]):
                F=taken.union(cycles[r])
                S.add(len(F));rec(r+1,F)
    rec(0,set())
    return S

def word(real,nodes):
    path=[]
    for i,u in enumerate(nodes):
        prev=nodes[i-1];nxt=nodes[(i+1)%len(nodes)]
        start=real[prev,u][1];end=real[u,nxt][0]
        assert start<=end
        path+=list(range(start,end+1))
    return path

def good(L,k=12):
    s=0
    while s+1<len(L) and L[s+1]==L[s]+1:s+=1
    return s+1<len(L) and all(i>=L[s]+k for i in L[s+1:])

def full_pair(n,A,real,v,sign):
    W=[[],[]]
    for t in range(2):
        for c in range(3):
            i=3*t+c;j=3*t+(c+1)%3;h=3*t+(c+2)%3
            parts=[]
            for nodes in ([i,j,i,h],[j,h]):
                L=word(real,nodes)
                if sign<0:L=L[::-1]
                L=[sign*(x-v)%n for x in L]
                a=L.index(min(L))
                L=L[a:]+L[:a]
                parts.append(L)
            if all(map(good,parts)):break
        else:raise AssertionError((v,sign,t))
        W[t].append(parts[0])
        W[1-t].append(parts[1])
    return [sorted(w,reverse=True) for w in W]

def verify(n,E,v,sg,W):
    # A row is (site,time), after translating v to 0 and H to the forward cycle.
    k=sum(map(len,W));assert k==12
    assert all(good(L,k) for L in W)
    path=[]
    def add(i,t):
        assert 0<=t<n and 0<=i<n
        path.append((i,t))
    last=0;h=0
    for idx,L in enumerate(W):
        m=L[0];b=0
        while b+1<len(L) and L[b+1]==L[b]+1:b+=1
        if idx==0:
            for i in range(m):add(i,i)
            b=0
        else:
            assert m+b<last
            for i in range(last-1,m+b,-1):add(i,i+h)
        for r in range(b,len(L)):add(L[r],m+h+r)
        h+=len(L);last=m
    for i in range(last-1,-1,-1):add(i,i+h)
    assert len(set(path))==len(path)
    def old(i,t):
        return (i+1,t+1) if i<t else (i,t)
    assert old(*path[0])==(0,0)
    extra=Counter()
    for (i,t),(j,u) in zip(path,list(map(lambda z:old(*z),path[1:]))+[(0,k)]):
        if (i,t)==(j,u):continue
        assert u==t+1
        if j==(i+1)%n:continue
        a,b=(v+sg*i)%n,(v+sg*j)%n
        e=(a,b) if sg>0 else (b,a)
        assert e in E
        extra[e]+=1
    return extra

def test(R=30):
    n,p,E,A,real=build(R)
    C=shortcycles(n,E,12)
    H=sizes(C)
    print('n',n,'cycles',sorted(map(len,C)),'totals',sorted(H))
    assert 12 not in H and len(C)==10
    for sg,v in product((1,-1),range(n)):
        P,Q=full_pair(n,A,real,v,sg)
        stats=verify(n,E,v,sg,P)+verify(n,E,v,sg,Q)
        assert stats==Counter(real.values())
    print('passed',4*n,'integer launch schedules, path length',len(p),'endpoint gap',p[-1]-p[0])

if __name__=='__main__':test()
