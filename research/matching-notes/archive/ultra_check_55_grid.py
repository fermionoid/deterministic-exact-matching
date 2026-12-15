"""Independent verifier for ordered routing, with one or two shared pairs per position."""
from itertools import combinations
from collections import defaultdict
def edge(x,y):
    assert x!=y
    return (min(x,y),max(x,y))
def graph(n,double):
    paths=[[] for _ in range(n)];Z={};m=2*n
    # Vertex mates have binary names differing by the last bit.
    for i,j in combinations(range(n),2):
        Z[i,j]=Z[j,i]=m
        paths[i].append(m)
        if double:paths[i].append(m+2);paths[j].append(m+2)
        paths[j].append(m+1)
        m+=4 if double else 2
    non=set()
    for i,P in enumerate(paths):
        P.append(2*i+1) # close each row by y_i -> x_i
        for u,v in zip(P,P[1:]+P[:1]):
            e=edge(u^1,v)
            assert e not in non and (e[0]^e[1])!=1
            non.add(e)
    return paths,Z,non,m
def check_paths(n,double=False):
    P,Z,E,N=graph(n,double);U=2*n
    adj=[[] for i in range(N)]
    for a,b in E:adj[a].append(b);adj[b].append(a)
    # All first-return paths to the same entry port would violate uniqueness.
    def closed(start,u,seen):
        for w in adj[u^1]:
            if w==start:return True
            if w<U:continue
            b=1<<(w//2)
            if not b&seen and closed(start,w,seen|b):return True
        return False
    if double and n>5:raise ValueError
    for u in range(U,N):assert not closed(u,u,1<<(u//2))
    def walk(u,seen):
        for v in adj[u]:
            if v<U:
                if v%2:yield v//2,seen
                continue
            b=1<<(v//2)
            if not b&seen:yield from walk(v^1,seen|b)
    R=[];end=set()
    for i in range(n):
        for j,W in walk(i*2,0):
            assert j<=i
            R.append(W);end.add((i,j))
    assert all((i,i) in end for i in range(n))
    if not double:
        cover=[(i,i+1) for i in range(0,n-1,2)]
        if n%2:cover.append((n-2,n-1))
        cut=sum(1<<(Z[i,j]//2) for i,j in cover)
        assert cut.bit_count()==(n+1)//2 and all(cut&m for m in R)
        # Each path contains at least one F position. Check distinct paths
        # via bit sets of path indices containing each position.
        occ=defaultdict(int)
        for i,m in enumerate(R):
            while m:
                a=m&-m;m-=a;occ[a]|=1<<i
        for m in R:
            z=0
            while m:
                a=m&-m;m-=a;z|=occ[a]
            assert z==(1<<len(R))-1
    return len(R)
def cycles(k,stride,double):
    n=k*stride;h=n//2
    P,Z,E,N=graph(n,double)
    words='H'+'HV'*(h-1)+'V'+'V'+'VH'*(h-1)+'H'
    touched=set();count=0
    row={}
    for i,Q in enumerate(P):
        for f,W in [('H',Q),('V',[x^1 for x in reversed(Q)])]:
            row[i,f]=(W,{x//2:j for j,x in enumerate(W)})
    for s in range(k):
        a=b=3*s;trace=[]
        for t,w in enumerate(words):
            if a==b:assert words[t-1]==w
            else:trace.append((a,b,w))
            if w=='H':b=(b+1)%n
            else:a=(a-1)%n
        assert a==b==3*s
        route=[]
        for (i,j,w),(u,v,f) in zip(trace,trace[1:]+trace[:1]):
            h0=i if w=='H' else j
            assert (u if w=='H' else v)==h0
            W,B=row[h0,w]
            start=B[Z[i,j]//2];finish=B[Z[u,v]//2]
            out,B2=row[u if f=='H' else v,f]
            assert W[finish]==out[B2[Z[u,v]//2]]
            assert finish!=start
            Q=W[start:finish] if finish>start else W[start:]+W[:finish]
            route+=Q
        for x,y in zip(route,route[1:]+route[:1]):
            assert (x//2) not in touched
            touched.add(x//2)
            assert edge(x^1,y) in E
        count+=1
    assert count==k
    return len(touched)
if __name__=='__main__':
    for two,top in [(False,8),(True,4)]:
        for n in range(2,top+1):print('paths',n,two,check_paths(n,two),flush=True)
    for two in (False,True):
        for stride in (6,10):
            print('cycles',two,stride,[cycles(k,stride,two) for k in range(1,21)],flush=True)

