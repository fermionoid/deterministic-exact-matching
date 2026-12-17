"""Exact Laurent polynomials. No assignment of numerical edge weights.
Both cost-two entries and two consecutive unit-cost entries are tested.
"""
from collections import Counter,defaultdict
from itertools import combinations,permutations
one={():1}
def plus(*a):
    u=Counter()
    for x in a:u.update(x)
    return {m:v for m,v in u.items() if v}
def scale(a,k):return {m:v*k for m,v in a.items() if v*k}
def times(*polys):
    result=one
    for poly in polys:
        new=Counter()
        for a,x in result.items():
            for b,y in poly.items():
                m=Counter(dict(a));m.update(dict(b))
                key=tuple(sorted((e,n) for e,n in m.items() if n))
                new[key]+=x*y
        result={m:v for m,v in new.items() if v}
    return result
def inv(a):
    (p,c),=a.items()
    assert c==1
    return {tuple((i,-v) for i,v in p):1}
def det3(Q):
    return plus(*(scale(times(*(Q[i][j] for i,j in enumerate(p))),
                       (-1)**sum(x>y for x,y in combinations(p,2)))
                  for p in permutations(range(3))))
class Network:
    def __init__(self):self.adj=defaultdict(list);self.m=0
    def edge(self,u,v,c):
        z={((self.m,1),):1}
        self.m+=1;self.adj[u].append((v,c,z))
        return z
    def walks(self,s,k):
        got=defaultdict(dict)
        def visit(u,c,arc,seen):
            assert u not in seen,(u,c,arc)
            got[u,c]=plus(got[u,c],arc)
            for v,w,x in self.adj[u]:
                if c+w<=k:visit(v,c+w,times(arc,x),seen|{u})
        visit(s,0,one,set())
        return got

def counter(n,unit):
    G=Network()
    f=lambda i:('f',i)
    g=lambda i:('g',i)
    Z=[G.edge(f(i),f(i+1),0) for i in range(n-1)]
    W=[G.edge(g(i+1),g(i),0) for i in range(n-1)]
    a=[];b=[];c=[];d=[]
    for i in range(n):
        x=G.edge(i,f(i),1)
        if unit:
            y=times(G.edge(i,('d',i),1),G.edge(('d',i),g(i),1))
        else:y=G.edge(i,g(i),2)
        p=G.edge(f(i-1),i,0) if i>0 else one
        q=G.edge(g(i+1),i,0) if i+1<n else one
        a.append(times(x,inv(times(*Z[:i]))))
        b.append(times(p,*Z[:max(i-1,0)]))
        c.append(times(y,inv(times(*W[i:]))))
        d.append(times(q,*W[i+1:]))
    S=[{}]
    for i in range(n):S.append(plus(S[-1],times(a[i],b[i])))
    B=[]
    for i in range(n):
        obs=G.walks(i,2);row=[]
        for j in range(n):
            ab=times(a[i],b[j]);cd=times(c[i],d[j])
            delta=plus(S[j],scale(S[i+1],-1))
            B2=inv(cd)
            B1=plus(inv(ab),scale(times(delta,B2),-1))
            row.append(B1)
            assert obs[j,0]==(one if j==i else {})
            assert obs[j,1]==(ab if i<j else {})
            assert obs[j,2]==(times(ab,delta) if i<j else cd if i>j else {})
            assert plus(obs[j,0],times(B1,obs[j,1]),times(B2,obs[j,2]))==one
        B.append(row)
    # Every six consecutive indices give a nonsingular upper 3 by 3 block.
    for i in range(n-5):
        assert det3([row[i+3:i+6] for row in B[i:i+3]])
    return n*n
def two_lanes(n):
    G=Network()
    v=lambda i:('v',i)
    u=lambda i:('u',i)
    for i in range(n):
        G.edge(v(i),v(i+1),0)
        G.edge(u(i),u(i+1),0)
        G.edge(v(i),u(i+1),0)
    top=G.walks(v(0),0);bot=G.walks(u(0),0)
    A=top[v(n),0];B=bot[u(n),0];T=top[u(n),0]
    P=[(top[u(i),0],bot[u(i),0]) for i in range(n+1)]
    Q=[]
    for i in range(n+1):
        z=G.walks(v(i),0)
        assert not z[u(i),0]
        Q.append((z[u(n),0],z[v(n),0]))
    def variables(pair):return {e for poly in pair for m in poly for e,c in m}
    mask=[]
    for i,(f,b) in enumerate(P):
        assert not variables(P[i])&variables(Q[i])
        row=[]
        for j,(g,a) in enumerate(Q):
            z=plus(times(B,f,a),times(A,b,g),scale(times(T,b,a),-1))
            assert bool(z)==(i!=j)
            row.append(bool(z))
        mask.append(row)
    assert all(not mask[i][i] and mask[i][i+1] for i in range(n))
    if n>=2:
        L=[[times(a,q),times(b,q),times(b,g)]
           for (a,b),(q,g) in zip(P[:3],Q[:3])]
        assert det3(L)
    return (n+1)**2,n

if __name__=='__main__':
    for unit in (False,True):
        print("unit costs only",unit,"entries",sum(counter(n,unit) for n in (1,2,3,6,9,12,24)))
    ans=list(map(two_lanes,(1,2,3,6,10,16)))
    print("pairs, exceptions",sum(x for x,y in ans),sum(y for x,y in ans))

