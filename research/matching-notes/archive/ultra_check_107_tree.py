"""Exact local examples for a free circle. Enumerate graph matchings
by vertices, independently compute the crossing tree and lists.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations

def perfect(N,E):
    adj=defaultdict(list)
    for m,(a,b,c,p) in enumerate(E):
        adj[a].append((b,c,p,m));adj[b].append((a,c,p,m))
    @lru_cache(None)
    def sub(B):
        if not B:return Counter({(0,0):1})
        x=(B&-B).bit_length()-1
        out=Counter()
        for y,c,p,m in adj[x]:
            if B>>y&1:
                for (r,w),f in sub(B^(1<<x)^(1<<y)).items():
                    out[r^p,c+w]+=f
        return out
    return sub((1<<N)-1)

def crossing(n,C):
    # each item (name, endpoint, endpoint, price, label)
    G={name:{} for name,*_ in C}
    A={name:sorted((u,v)) for name,u,v,*_ in C}
    w={name:c for name,u,v,c,p in C}
    p={name:r for name,u,v,c,r in C}
    def cost(x,prev):
        return w[x]+sum(cost(t,x) for t in G[x] if t!=prev)
    for x,(u,v) in A.items():
        for y,(a,b) in A.items():
            pts=[z for z in (a,b) if u<z<v]
            if len(pts)==1:G[x][y]=pts[0]
    assert sum(map(len,G.values()))==2*(len(G)-1)
    seen={C[0][0]};old=set()
    while seen!=old:
        old=seen.copy()
        seen.update(y for x in old for y in G[x])
    assert set(G)==seen
    marked=[];listed=[]
    for x,turn in G.items():
        N=sorted(turn,key=turn.get)
        W=[cost(y,x) for y in N]
        for i in range(len(N)-1):
            if W[i]+W[i+1]>=0:marked.append((x,N[i],N[i+1]))
        for i in range(len(N)-2):
            val=W[i]+2*W[i+1]+W[i+2]
            if val>=0:listed.append((x,N[i],N[i+2],val))
    return marked,listed

def circle(n):
    return [(i,(i+1)%n,0,0) for i in range(n)]
def tight():
    C=[('e',0,2,1,0),('f',4,6,0,0),('h',1,5,0,0),('t',3,7,0,1)]
    E=circle(8)+[(u,v,c,p) for name,u,v,c,p in C if name!='f']
    E.extend([(8,9,0,0),(4,8,0,1),(6,9,0,1),(0,8,0,0),(2,9,0,0)])
    A=perfect(10,E)
    assert A[1,1]==1 and sum(t for (p,w),t in A.items() if p)==1
    assert perfect(4,[(2,3,0,0),(0,1,1,0),(0,2,0,0),(1,3,0,0)])==Counter({(0,1):1,(0,0):1})
    marks,L=crossing(8,C)
    assert len(L)==1 and L[0][0]=='h' and set(L[0][1:3])=={'e','f'} and L[0][3]==1
    print("C8",A,marks,L)
def many(n):
    m=2*n-1
    seq=['f']
    prices={'f':n+3}
    for i in range(1,m+1):
        t,e,h='t%d'%i,'e%d'%i,'h%d'%i
        prices[h]=0
        if i%2:
            seq.extend([t,e,h,e,t])
            prices[t]=-2;prices[e]=1
        else:seq.append(h)
    seq.append('f')
    seq.extend('h%d'%i for i in range(m,0,-1))
    assert len(seq)==8*n
    C=[(key,*[u for u,x in enumerate(seq) if x==key],w,int(key=='f')) for key,w in prices.items()]
    E=circle(len(seq))+[(u,v,c,p) for key,u,v,c,p in C]
    A=perfect(len(seq),E)
    assert min(w for p,w in A)==0 and A[0,0]==2
    assert min(w for p,w in A if p)==3 and A[1,3]==1
    M,L=crossing(len(seq),C)
    assert len(M)==len(L)==n and len({x for x,y,z,w in L})==n
    assert all('f' in (y,z) and w==1 for x,y,z,w in L)
    print("n,vertices,PM,marked,listed",n,len(seq),sum(A.values()),len(M),len(L))
if __name__=='__main__':
    tight()
    for n in range(1,9):many(n)


def halves(n):
    # Arc-incidence equality after omitting the zero-weight cycle/UV edges.
    seq=['f']
    for i in range(1,2*n):
        t,e,h='t%d'%i,'e%d'%i,'h%d'%i
        seq.extend([t,e,h,e,t] if i%2 else [h])
    seq.append('f')
    seq.extend('h%d'%i for i in range(2*n-1,0,-1))
    P={s:[i for i,x in enumerate(seq) if s==x] for s in set(seq)}
    L,R=P['f']
    def check(feat,port):
        S=[u for x in feat for u in P[x]]+port
        S.sort()
        assert len(S)==len(set(S))
        assert all((i-j)%2 for i,j in zip(S,S[1:]+S[:1]))
    def arms(a,b):return [z+str(i) for i in range(a,b)
                          for z in (['h','t','e'] if i%2 else ['h'])]
    I=range(1,2*n,2)
    full=arms(1,2*n)
    for i in I:
        t,h='t%d'%i,'h%d'%i
        for u,v in (P['e%d'%i],P['e%d'%i][::-1]):
            check(arms(1,i)+[t],[L,v])
            check(arms(i+1,2*n)+[t],[u,R])
            check([h],[u,v])
        for j in I:
            if i<j:
                A=arms(1,j)+['t%d'%j]
                B=arms(i+1,2*n)+[t]
                D=arms(i+1,j)+[t,'t%d'%j]
                assert Counter(A+B)==Counter(full+D)
                for u in P['e%d'%i]:
                    for v in P['e%d'%j]:check(D,[u,v])
if __name__=='__main__':
    for n in range(1,21):halves(n)
    print("half and cross certificate verified, n=1..20")
