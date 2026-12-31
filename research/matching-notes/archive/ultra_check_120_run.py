"""Independent deterministic specialization and paired graphic extraction."""
from ultra_check_120_id import cycle,ker,det,diag,trace_formula,ridge
from collections import Counter,deque
from itertools import permutations
from random import Random
from math import gcd

stats=Counter()
def trim(p):
    p=list(p)
    while p and not p[-1]: p.pop()
    if p:
        g=gcd(*p)
        p=[v//g for v in p]
    return p

def gcddeg(a,b):
    a,b=trim(a),trim(b)
    while b:
        while len(a)>=len(b):
            a=trim([b[-1]*x-a[-1]*y for x,y in zip(a,[0]*(len(a)-len(b))+b)])
        a,b=b,a
    return len(a)-1

def good(P):
    return P[-1]!=0 and gcddeg(P,[j*t for j,t in enumerate(P) if j])==0

def match(order,p):
    j=order.index(p)
    Z=order[j+1:]+order[:j]
    return list(zip(Z[::2],Z[1::2]))

def choose(V,W,p):
    n=len(V)
    m=n//2
    a,b=match(V,p),match(W,p)
    pa=dict.fromkeys(a,1)
    pb=dict.fromkeys(b,1)
    label={}
    for u,v in a+b:
        label[u]=label.get(u,{u})
        label[v]=label.get(v,{v})
        joined=label[u]|label[v]
        for w in joined: label[w]=joined
    comps=sorted(set(tuple(sorted(Z)) for Z in label.values()))
    for j,C in enumerate(comps,1):
        e=next(e for e in a if e[0] in C)
        pa[e]=2**(j*(len(C)//2))
    for u in range(4*m*m+2):
        A=cycle(V,[pa.get((V[i-1],v),u) for i,v in enumerate(V)])
        B=cycle(W,[pb.get((W[i-1],v),u) for i,v in enumerate(W)])
        c,G,_=trace_formula(A,B,diag([1]*n))
        if not u: assert good(c)
        elif good(c):
            stats['max first u']=max(stats['max first u'],u)
            return A,B
    raise AssertionError((V,W,p))

def full(G):
    return all(det([r[1:] for r in Z[1:]]) for Z in G[1:])

def specialize(A,B,i):
    n=len(A)
    m=n//2
    x=[1]*n
    def evalat(X):
        c,G,_=trace_formula(A,B,diag(X))
        return c,[0]+[Z[i][i] for Z in G[1:]],G
    c,g,G=evalat(x)
    d=gcddeg(c,g)
    assert good(c)
    stats['initial bad']+=bool(d)
    stats['max initial gcd']=max(d,stats['max initial gcd'])
    while d:
        old=d
        for j in range(n):
            if i==j:continue
            for u in range(1,4*m+5):
                y=x[:]
                y[j]+=u
                a,b,H=evalat(y)
                if good(a) and gcddeg(a,b)<old:
                    x,c,g,G=y,a,b,H
                    d=gcddeg(c,g)
                    break
            if d<old:break
        assert d<old
        stats['reductions']+=1
    for y in range(m*(n-1)+1):
        z=x[:]
        z[i]+=y
        C,H,_=trace_formula(A,B,diag(z))
        assert C==[a+y*b for a,b in zip(c,g)]
        if full(H):
            stats['max y']=max(y,stats['max y'])
            return z,H
    raise AssertionError((i,x))

def forest(n,E,I):
    adj=[[] for _ in range(n)]
    for i in I:
        u,v=E[i]
        adj[u].append((v,i))
        adj[v].append((u,i))
    return adj

def groups(n,E,I):
    adj=forest(n,E,I)
    unseen=set(range(n))
    comps=[]
    while unseen:
        u=min(unseen)
        C={u}
        q=[u]
        for y in q:
            for v,_ in adj[y]:
                if v not in C: C.add(v);q.append(v)
        comps.append(C)
        unseen-=C
    assert len(I)==n-len(comps)
    return comps

def path(adj,e):
    u,v=e
    q=[u]
    prev={u:[]}
    for x in q:
        if x==v:return prev[x]
        for y,i in adj[x]:
            if y not in prev:
                prev[y]=prev[x]+[i]
                q.append(y)
    return None

def exchange(n,A,B,I):
    while True:
        if len(I)==n-1: return I,None,None
        outside=set(range(len(A)))-I
        fa,fb=forest(n,A,I),forest(n,B,I)
        edges=[[] for _ in A]
        queue=deque()
        prev={}
        goal=set()
        for e in sorted(outside):
            left,right=path(fa,A[e]),path(fb,B[e])
            if left is None: prev[e]=[e];queue.append(e)
            else:
                for i in left: edges[i].append(e)
            if right is None: goal.add(e)
            else: edges[e]+=right
        while queue:
            e=queue.popleft()
            if e in goal:
                I=I.symmetric_difference(prev[e])
                stats['nontrivial exchange']+=len(prev[e])>1
                groups(n,A,I);groups(n,B,I)
                break
            for j in edges[e]:
                if j not in prev:
                    prev[j]=prev[e]+[j]
                    queue.append(j)
        else:
            Z=set(prev)
            X=groups(n,A,I-Z)
            Y=groups(n,B,I&Z)
            for i in range(len(A)):
                if i in Z: assert any(set(B[i])<=S for S in Y)
                else: assert any(set(A[i])<=S for S in X)
            assert 2*n-len(X)-len(Y)==len(I)<n-1
            return I,X,Y

def extract(V,W,A,B,x,H,d):
    n=len(V)
    alpha,beta=ker(A),ker(B)
    left,right,records=[],[],[]
    I=set()
    while True:
        I,X,Y=exchange(n,left,right,I)
        if X is None:
            stats['tree pairs']+=1
            stats['max records']=max(stats['max records'],len(records))
            assert len({records[e] for e in I})==n-1
            assert len(groups(n,left,I))==len(groups(n,right,I))==1
            return left,right,I
        def val(M,S,T):
            return sum(alpha[u]*M[u][v]*beta[v] for u in S for v in T)
        U,Z=next((S,T) for S in X for T in Y if val(H[d],S,T))
        R=set(V)
        y=x[:]
        while len(R)>2*d-1:
            removed=None
            for j in sorted(R):
                old=y[j]
                y[j]=0
                _,G,_=trace_formula(A,B,diag(y))
                if val(G[d],U,Z):
                    removed=j
                    break
                y[j]=old
            assert removed is not None
            R.remove(removed)
        e,f=ridge(V,R),ridge(W,R)
        assert len(e)==len(f)==2 and len(set(e)&U)==len(set(f)&Z)==1
        assert (e,f) not in set(zip(left,right))
        left.append(e)
        right.append(f)
        records.append(tuple(sorted(R)))
        stats['records']+=1

def run():
    rng=Random(120)
    for n in (3,5,7,9,11,13):
        V=tuple(range(n))
        if n<=7:
            allW=[(0,)+p for p in permutations(V[1:]) if p[0]<p[-1]]
        else:
            allW=[V,tuple(reversed(V)),tuple(2*i%n for i in V)]+[
                tuple(rng.sample(V,n)) for _ in range(16)]
        for num,W in enumerate(allW):
            A,B=choose(V,W,num%n)
            stats['orders']+=1
            x,H=specialize(A,B,(3*num+1)%n)
            stats['ranks']+=n//2
            if n<=5 or n==7 and num%15==0 or n>7 and num<4:
                for d in range(1,n//2+1):
                    extract(V,W,A,B,x,H,d)
        print(n,dict(stats))

if __name__=='__main__':
    run()

