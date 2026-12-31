"""Enumerate projected bags of a Petersen obstruction. No label or cost pruning."""
from itertools import product,permutations
from collections import Counter
E=[(i,i+5) for i in range(5)]+[(i+5*j,5*j+((i+j+1)%5)) for j in range(2) for i in range(5)]
def union(edges):
    C=[1<<i for i in range(10)]
    for j in edges:
        a,b=E[j]
        S=C[a]|C[b]
        for i in range(10):
            if S>>i&1:C[i]=S
    return C
def ok(edges,req):
    # parity consistent odd degrees and 4 endpoints ⇒ connected for both pairs is sufficient
    C=union(edges)
    return all(C[a]==C[b] for a,b in req)
def solve(T,step=3):
    A=[v for v,w in T];B=[w for v,w in T]
    X={a%5 for a,b in T if a!=b}
    if len(X)!=sum(a!=b for a,b in T):return
    F=set(range(5))-X
    for a,b in T:
        if a==b and a%5 in X:return
    if max((A+B).count(a) for a in range(10))==6:return
    D=[]
    for i in range(10):
        h=[(1-(A[j]==i)-(B[j-2]==i))%2 for j in range(3)]
        r=3-(i%5 in X)-sum(h)
        if r<0 or r%2:return
        a=[set(permutations([j for j,x in enumerate(h) if x]+[s]*(r))) for s in range(3)]
        D.append(set.union(*a))
    P=[-1]*15;J=[[i for i,e in enumerate(E) if i not in X and v in e] for v in range(10)]
    def rec(todo):
        if not todo:
            M=[set(j for j in range(15) if P[j]==i) for i in range(3)]
            if step>=1:
                for i in range(3):
                    if not ok(F^M[i],[(A[i-2],A[i-1]),(B[i],B[i-1])]):return
            if step>=2:
                for k in range(3):
                    if not ok(M[k-1]|M[k-2],[(B[k],A[k-2]),(A[k-1],B[k-1])]):return
            yield tuple(P)
            return
        v=max(todo,key=lambda v:sum(P[j]!=-1 for j in J[v]))
        for row in D[v]:
            if all(P[j] in (-1,x) for j,x in zip(J[v],row)):
                ch=[j for j in J[v] if P[j]<0]
                for j,x in zip(J[v],row):P[j]=x
                yield from rec(todo-{v})
                for j in ch:P[j]=-1
    yield from rec(set(range(10)))
def configs():
    for T in product([(i,i) for i in range(10)]+[(i,(i+5)%10) for i in range(10)],repeat=3):
        if T[0][0]:continue # fixing first bag
        if T[0][1]==0 and any(a!=b for a,b in T):continue
        yield T
if __name__=='__main__':
 for s in range(3):
    cnt=Counter()
    for T in configs():
        for p in solve(T,s):
            key=(sum(a!=b for a,b in T),len(set(a for a,b in T)))
            if s==2 and not cnt[key]:print(T,p)
            cnt[key]+=1
    print(s,cnt)
