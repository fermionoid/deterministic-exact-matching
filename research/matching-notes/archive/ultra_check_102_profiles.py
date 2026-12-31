"""Finite-field screen over ALL hyperplane zero patterns per specialization.
None of these specializations certifies an upper bound over the rational field.
"""
from random import Random
from itertools import combinations
from collections import Counter
P=1000000007

def base(A):
    n=len(A)
    T=[[(int(i==j)-A[i][j])%P for j in range(n)]+[int(i==j) for j in range(n)] for i in range(n)]
    for i in range(n):
        r=next(j for j in range(i,n) if T[j][i])
        T[i],T[r]=T[r],T[i]
        c=pow(T[i][i],-1,P)
        T[i]=[x*c%P for x in T[i]]
        for j in range(n):
            if j!=i and T[j][i]:
                T[j]=[(x-y*T[j][i])%P for x,y in zip(T[j],T[i])]
    return [v[n:] for v in T]

def evaluate(n,k,d,E,R):
    W=1<<k;h=d*W
    A=[[0]*n for _ in range(n)]
    parents=[0]*(W*n)
    arcs=[]
    for u,v,c in E:
        x=R.randrange(1,P)
        if not c:A[u][v]+=x
        arcs.append((u,v,c,x))
        for j in range(W):
            if not c&j:parents[v*W+(c|j)]|=1<<(u*W+j)
    G=base(A)
    q=[[0]*h for _ in range(n)]
    for c in range(d):
        for v in range(n):q[v][c]=G[v][n-d+c]
    for S in range(1,W):
        for u,v,c,x in arcs:
            if not c&S:continue
            for a in range(d):
                y=x*q[v][(S^c)*d+a]%P
                for j in range(n):
                    q[j][d*S+a]=(q[j][d*S+a]+G[j][u]*y)%P
    def state(v,S):
        return tuple(q[v][i-d*S] if i//d&S==S else 0 for i in range(h))
    cols=[state(v,S) for v in range(n) for S in range(W)]
    for v in range(n-d):
        a=[0]*h
        for u,w,c,x in arcs:
            if u==v:a=[(u0+x*v0)%P for u0,v0 in zip(a,cols[w*W+c])]
        assert a==q[v]
    def reduce(B,x):
        for i,row in B:
            if x[i]:
                v=x[i]
                x=tuple((a-v*b)%P for a,b in zip(x,row))
        return x
    marks={}
    for j,x in enumerate(cols):
        if any(x):
            c=pow(next(a for a in x if a),-1,P)
            x=tuple(a*c%P for a in x)
        marks[x]=marks.get(x,0)|1<<j
    vectors=list(marks)
    vecpred=[]
    for x in vectors:
        pred=0
        for j in range(W*n):
            if marks[x]>>j&1:pred|=parents[j]
        vecpred.append(pred)
    seen=set();high=0;top=0
    def walk(B,i0):
        nonlocal high,top
        closed=0;pred=0
        choices=[]
        for j,x in enumerate(vectors):
            r=reduce(B,x)
            if any(r):
                pred|=vecpred[j]
                if len(B)+1<h and j>=i0:choices.append((j,r))
            else:closed|=marks[x]
        if closed in seen:return
        seen.add(closed)
        peak=closed&pred
        high=max(high,peak.bit_count())
        top=max(top,(peak&sum(1<<(v*W) for v in range(n))).bit_count())
        # Visit the lexicographically least available basis of each flat first.
        for j,r in choices:
            pivot=next(t for t,x in enumerate(r) if x)
            c=pow(r[pivot],-1,P)
            walk(B+[(pivot,tuple(a*c%P for a in r))],j+1)
    walk([],0)
    return high,top,len(seen)

def run(k,d,cap,N):
    rng=Random(10202+k+10*d)
    ctr=Counter()
    sample=None;hi=0
    for _ in range(N):
        n=rng.randrange(d+2,cap+1)
        E=[]
        def color():return rng.choice([0,0,0]+[1<<i for i in range(k)])
        for i in range(n-d):
            E.append((i,rng.randrange(n-d,n),0 if rng.random()<.8 else color()))
            for _ in range(rng.randrange(1,4)):
                E.append((i,rng.randrange(n),color()))
        best,top,num=evaluate(n,k,d,E,rng)
        ctr[best]+=1;ctr["flat tests"]+=num;ctr["max layer0"]=max(ctr["max layer0"],top)
        if best>hi:hi=best;sample=(n,E)
    print("d, k, graphs",d,k,N,ctr,flush=True)
    print("one peak",hi,sample,flush=True)
if __name__=="__main__":
    run(1,1,9,200)
    run(2,1,8,600)
    run(1,2,10,300)

