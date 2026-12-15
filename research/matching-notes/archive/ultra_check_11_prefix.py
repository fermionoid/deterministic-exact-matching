"""Exhaust all cost prefixes for each tested graph. Python ints only.
Run with python3 -B, NetworkX installed, from the manuscript directory.
"""
import sys
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from random import Random
import uniform_holes as paper


def bezout(a,b):
    # a>0, b any nonzero integer; use the Euclidean algorithm on |b|.
    x,y,u,v=1,0,0,1
    t=abs(b)
    while t:
        q=a//t
        a,t=t,a-q*t
        x,y,u,v=u,v,x-q*u,y-q*v
    return a,x,y if b>0 else -y


class Module:
    """Row-echelon Z-basis. No rational ranks or modular surrogates."""
    def __init__(self,d):
        self.d=d
        self.B={}
    def add(self,row):
        r=list(row)
        for j in range(self.d):
            if not r[j]:
                continue
            if j not in self.B:
                self.B[j]=r if r[j]>0 else [-x for x in r]
                return
            w=self.B[j]
            a,b=w[j],r[j]
            if b%a==0:
                q=b//a
                r=[x-q*y for x,y in zip(r,w)]
            else:
                g,s,t=bezout(a,b)
                assert s*a+t*b==g and g>0
                self.B[j]=[s*x+t*y for x,y in zip(w,r)]
                r=[(a//g)*y-(b//g)*x for x,y in zip(w,r)]
                assert self.B[j][j]==g
            assert r[j]==0
    def contains(self,row):
        r=list(row)
        for j in range(self.d):
            if not r[j]:
                continue
            if j not in self.B or r[j]%self.B[j][j]:
                return False
            w=self.B[j]
            q=r[j]//w[j]
            r=[x-q*y for x,y in zip(r,w)]
        return True


def selftest():
    L=Module(3)
    L.add([1,0,0]); L.add([1,2,0]); L.add([1,0,6])
    assert not L.contains([1,1,0]) and not L.contains([1,0,2])
    L.add([1,-3,0]); L.add([1,0,4])
    assert L.contains([1,1,0]) and L.contains([1,0,2])
    assert not L.contains([1,0,1])
    L.add([1,0,-7])
    assert L.contains([1,0,1])


def all_rows(n,E):
    """Map tuple of edge IDs to (cost, parity, hole), hole -1 if even."""
    adj=[[] for _ in range(n)]
    for i,(u,v,c,p) in enumerate(E):
        adj[u].append((v,i,c,p))
        adj[v].append((u,i,c,p))
    ans={}
    def visit(live,hole,w,p,chosen):
        if not live:
            ans[tuple(sorted(chosen))]=(w,p,hole)
            return
        u=(live&-live).bit_length()-1
        rest=live^(1<<u)
        for v,i,c,q in adj[u]:
            if rest>>v&1:
                visit(rest^(1<<v),hole,w+c,p^q,chosen+[i])
    for hole in range(n) if n%2 else [-1]:
        visit(((1<<n)-1)^(0 if hole<0 else 1<<hole),hole,0,0,[])
    return ans


def minima(n,A):
    h=[None]*n
    for w,p,v in A.values():
        if h[v] is None or w<h[v]:
            h[v]=w
    return h


def row(M,m):
    v=[1]+[0]*m
    for i in M:
        v[i+1]=1
    return v


def prefixes(n,E,A,C,stats):
    assert C and C<=A.keys(),(n,E,C-A.keys())
    L=Module(len(E)+1)
    levels=defaultdict(list)
    for M,(w,p,h) in A.items():
        levels[w].append(M)
    stats['graphs']+=1
    stats['levels']+=len(levels)
    stats['truth']+=len(A)
    stats['listed']+=len(C)
    stats['incomplete']+=int(len(C)<len(A))
    stats['omitted']+=len(A)-len(C)
    for w in sorted(levels):
        for M in levels[w]:
            if M in C:
                L.add(row(M,len(E)))
        for M in levels[w]:
            if not L.contains(row(M,len(E))):
                raise AssertionError(('missing',n,E,w,M,sorted(C)))
            if M not in C:
                stats['omitted_at_min']+=int(w==min(levels))
    for t in [0,1]:
        opt=lambda S:min((A[M][0] for M in S if A[M][1]==t),default=None)
        assert opt(A)==opt(C)


def odd(n,E,stats,run_solver=False):
    A=all_rows(n,E)
    h=minima(n,A)
    if None in h or len(set(h))!=1:
        return False
    C=paper.catalog(n,E)
    assert C==sorted(set(C),key=lambda x:(A[x][0],x))
    prefixes(n,E,A,set(C),stats)
    if run_solver:
        # Replacing all labels must leave the actual list unchanged.
        assert paper.catalog(n,[(u,v,c,p^1) for u,v,c,p in E])==C
        for t in [0,1]:
            expect=min((w for w,p,v in A.values() if t==p),default=None)
            ans=paper.solve(n,E,t)
            if expect is None:
                assert ans is None
            else:
                cost,hole,M=ans
                assert A[tuple(M)]==(cost,t,hole) and cost==expect
            stats['solve']+=1
    return True


def even(n,E,o,stats):
    A=all_rows(n,E)
    R=[i for i in range(n) if i!=o]
    F=[i for i,(u,v,c,p) in enumerate(E) if o not in (u,v)]
    spokes={v:[i for i,e in enumerate(E) if set(e[:2])=={v,o}] for v in R}
    best=min(w for w,p,v in A.values())
    assert all(any(w==best and not set(M).isdisjoint(spokes[v])
                   for M,(w,p,_) in A.items()) for v in R)
    # Reconstruct the specified EVEN catalog independently of apex.
    reps={v:min(J,key=lambda i:(E[i][2],i)) for v,J in spokes.items()}
    a={v:E[reps[v]][2] for v in R}
    B=[(R.index(u),R.index(v),w-a[u]-a[v],0)
       for i in F for u,v,w,p in [E[i]]]
    C=set()
    for H in paper.catalog(n-1,B):
        I=[F[i] for i in H]
        v,=set(R)-{x for i in I for x in E[i][:2]}
        C.add(tuple(sorted(I+[reps[v]])))
    for v,J in spokes.items():
        if len(J)<2:
            continue
        # Choose ONE cheapest completion by exhaustive enumeration, deliberately
        # reversing tie order relative to the usual first enumeration.
        rep=reps[v]
        K=max(M for M,(w,_,_) in A.items() if w==best and rep in M)
        for e in J:
            C.add(tuple(sorted((set(K)-{rep})|{e})))
            if E[e][2]>E[rep][2]:
                stats['costly_spokes']+=1
            elif E[e][3]!=E[rep][3]:
                stats['tied_opposite']+=1
    prefixes(n,E,A,C,stats)
    for t in [0,1]:
        opt=min((w for w,p,v in A.values() if p==t),default=None)
        ans=paper.apex(n,E,o,t)
        if opt is None:
            assert ans is None
        else:
            w,M=ans
            assert A[tuple(M)]==(opt,t,-1) and w==opt,(n,E,o,t,ans,opt)
        stats['apex']+=1


def exhaustive():
    st=Counter()
    assert odd(1,[],st,True)
    print('single',dict(st))
    st=Counter()
    pairs=list(combinations(range(3),2))
    options=[t for k in [1,2] for t in combinations_with_replacement([-1,0,1],k)]
    for cost in product(options,repeat=3):
        E=[(u,v,w,j%2) for (u,v),t in zip(pairs,cost) for j,w in enumerate(t)]
        odd(3,E,st,True)
    print('triangle',dict(st),flush=True)
    st=Counter()
    options=[(c,p) for c in [-1,0,1] for p in [0,1]]
    for k in range(1,5):
        for choices in combinations_with_replacement(options,k):
            even(2,[(0,1,c,p) for c,p in choices],0,st)
    print('two',dict(st),flush=True)
    st=Counter()
    pairs=list(combinations(range(5),2))
    for state in product([None,0,1],repeat=len(pairs)):
        E=[(u,v,c,(u+v+c)%2) for (u,v),c in zip(pairs,state) if c is not None]
        odd(5,E,st)
    print('five',dict(st),flush=True)


def normalize(n,E):
    h=minima(n,all_rows(n,E))
    assert None not in h
    return [(u,v,c+h[u]+h[v],p) for u,v,c,p in E]


def lift(n,E,rng,j):
    o=rng.randrange(n+1)
    R=[v for v in range(n+1) if v!=o]
    def value():
        return rng.choice([0,-2,3,-(1<<340),1<<420] if j%7==0 else [-2,0,1,5])
    a=[value() for _ in R]
    G=[(R[u],R[v],w+a[u]+a[v],p) for u,v,w,p in E]
    for v in range(n):
        p=rng.randrange(2)
        G.append((o,R[v],a[v],p))
        if rng.random()<.6:
            G.append((R[v],o,a[v]+abs(value()),p^1))
        if j%6==0:
            G.append((o,R[v],a[v],p^1))
    rng.shuffle(G)
    return G,o


def random_graphs(count):
    rng=Random(900711)
    st=Counter(); ev=Counter()
    for j in range(count):
        n=[3,5,7,9,11,13][j%6]
        def edge(u,v,c):
            p=rng.randrange(2)
            return (u,v,c,p) if rng.randrange(2) else (v,u,c,p)
        if (j//6)%4==0:
            # Triangles meeting at vertex 0 yield many nested contractions.
            E=[edge(u,v,-n+i) for i in range(1,n,2)
               for u,v in [(0,i),(i,i+1),(i+1,0)]]
            for _ in range(n):
                u,v=rng.sample(range(n),2)
                E.append(edge(u,v,rng.randrange(1,20)*n*n))
        else:
            vals=([-1,0,1] if (j//6)%4==1 else [0] if (j//6)%4==2
                  else [-(1<<270),1<<197,-4,7,0])
            E=[edge(u,(u+1)%n,rng.choice(vals)) for u in range(n)]
            for _ in range(n+3):
                u,v=rng.sample(range(n),2)
                E.append(edge(u,v,rng.choice(vals)))
            E=normalize(n,E)
        rng.shuffle(E)
        assert odd(n,E,st,True)
        G,o=lift(n,E,rng,j)
        even(n+1,G,o,ev)
    print('random odd',dict(st),flush=True)
    print('random even',dict(ev),flush=True)


def dense():
    for n in [7,9,11]:
        E=[(i,j,-(1<<1024),int((i+j)%3==0)) for i,j in combinations(range(n),2)]
        st=Counter()
        assert odd(n,E,st,True)
        print('dense',n,dict(st),flush=True)


if __name__=='__main__':
    selftest()
    if len(sys.argv)==1 or sys.argv[1]=='small':
        exhaustive()
    if len(sys.argv)==1 or sys.argv[1]=='random':
        random_graphs(int(sys.argv[2]) if len(sys.argv)>2 else 360)
    if len(sys.argv)==1 or sys.argv[1]=='dense':
        dense()
