"""Third section checked using exact Z[zeta] arithmetic, including repeated edges."""
from itertools import combinations, product
from ultra_check_211_cube import tests

def graphs(n):
    # Group parallel edges by their least endpoint.
    def pack(i,degs,edges):
        if i==n:
            yield tuple(edges)
            return
        if degs[i]>sum(degs[i+1:]):return
        def add(j,remaining):
            if not remaining:
                yield from pack(i+1,degs,edges)
                return
            for k in range(j,n):
                if not degs[k]:continue
                degs[k]-=1
                edges.append((i,k))
                yield from add(k,remaining-1)
                edges.pop()
                degs[k]+=1
        yield from add(i+1,degs[i])
    yield from pack(0,[4]*n,[])

def direct(n,E,red):
    ans=[0]*(n+1)
    for S in combinations(range(2*n),n):
        d=[0]*n
        for i in S:
            a,b=E[i];d[a]+=1;d[b]+=1
        if d==[2]*n:ans[sum(red[i] for i in S)]+=1
    return ans

def independent(n,E):
    ans=0
    adj=[set() for _ in range(n)]
    for a,b in E:
        adj[a].add(b);adj[b].add(a)
    for I in product(range(2),repeat=n):
        if any(I[a] and I[b] for a,b in E):continue
        todo={i for i in range(n) if not I[i]}
        f=1
        while todo:
            part={todo.pop()};Q=list(part)
            for v in Q:
                for u in adj[v]&todo:
                    todo.remove(u);Q.append(u);part.add(u)
            if sum(a in part and b in part for a,b in E)%2:
                f=0;break
            f*=2
        ans+=f
    return ans

def rot(a,b,k):
    return ((a,b),(-b,a-b),(b-a,-a))[k%3]

def term(phi,E,red):
    p=[(1,0)]
    for (u,v),mark in zip(E,red):
        s=phi[u]+phi[v]
        if not mark and not s%3:return []
        q=[[0,0] for _ in range(len(p)+mark)]
        for i,(a,b) in enumerate(p):
            c,d=rot(a,b,s)
            q[i][0]+=c;q[i][1]+=d
            c,d=rot(a,b,-s)
            q[i+mark][0]-=c;q[i+mark][1]-=d
        p=q
    return p

def fourier(n,E,red):
    A=[0]*(2*n+1);B=[0]*(2*n+1)
    for col in product(range(3),repeat=n):
        for i,(x,y) in enumerate(term(col,E,red)):
            A[i]+=x;B[i]+=y
    assert not any(B) and not any(A[n+1:])
    assert not any(x%3**n for x in A)
    return [x//(-3)**n for x in A[:n+1]]

def check(n,E,red):
    assert len(E)==2*n==len(red)
    counts=direct(n,E,red)
    assert sum(counts)==independent(n,E)
    assert counts==fourier(n,E,red)
    return counts

def make(p):
    n=len(p)
    return tuple((i,(i+1)%n) for i in range(n))+tuple((p[i],p[(i+1)%n]) for i in range(n))

if __name__=="__main__":
    for n in range(6):
        num=0
        for E in graphs(n):
            red=[int((i+num)%3==0) for i in range(len(E))]
            check(n,E,red)
            num+=1
        print('n, number of labelled multiplicity patterns',n,num)
    for p in [(0,1,2),(0,2,4,1,3),(1,4,8,6,0,2,7,3,5)]:
        E=make(p);n=len(p)
        ans=check(n,E,[0]*n+[1]*n)
        assert ans==tests(p)
        print('p, 2-factors by d, total',p,ans,sum(ans))
    E=make((0,2,4,1,3));red=[0]*5+[1]*5
    terms=[term((0,b,0,a,a),E,red) for a,b in product((1,2),repeat=2)]
    coeff=[[sum(t[i][j] for t in terms) for j in range(2)] for i in range(6)]
    print('zero set 0,2, without (-3)^(-5)',coeff)
    assert coeff==[[x,0] for x in (-27,81,-54,-54,81,-27)]
