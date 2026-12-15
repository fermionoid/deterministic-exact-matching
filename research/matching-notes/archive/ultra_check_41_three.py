"""Search the three-chord case independently via boundary recoloring."""
from itertools import combinations
import random
import sys

def all_pairings(U):
    if not U:
        yield ()
        return
    a = min(U)
    for b in sorted(U - {a}):
        for p in all_pairings(U - {a,b}):
            yield ((a,b),)+p

def paths(A,B):
    incidence={}
    for E in (A,B):
        for u,v in E:
            incidence.setdefault(u,[]).append(v)
            incidence.setdefault(v,[]).append(u)
    for a in sorted(incidence):
        if len(incidence[a])!=1: continue
        b=a
        while incidence[b]:
            c=incidence[b].pop()
            incidence[c].remove(b)
            b=c
        yield a,b

def switch(A,B,a):
    p,q=map(set,(A,B))
    last=None
    while True:
        edge=next((e for e in p if a in e and e!=last),None)
        if edge is None: break
        a=sum(edge)-a
        p.remove(edge)
        q.add(edge)
        last=edge
        p,q=q,p
    return (p,q) if len(p)<len(q) else (q,p)

def fail(U,A):
    for i,t in enumerate(U):
        j,k=(i+1)%3,(i+2)%3
        four,empty=switch(A[j],A[k],U[k][0])
        assert len(empty)-len(four)==2
        path=list(paths(A[i],four))
        mixed=[(x,y) if x in t else (y,x) for x,y in path if x in t or y in t]
        if len(mixed)<2: return False
        (a,x),(b,y)=mixed
        if any(abs(i-j) in (1,5) for i,j in ((a,y),(b,x),(x,y))): return False
    return True

def search(n):
    T=((0,3),(1,5),(2,4))
    P=[list(all_pairings(set(range(n))-set(t))) for t in T]
    def same(i,j):
        test=set(T[i])
        return [[k for k,Y in enumerate(P[j]) if all((a in test)==(b in test) for a,b in paths(X,Y))] for X in P[i]]
    ij,ik,jk=same(0,1),same(0,2),same(1,2)
    jk=list(map(set,jk))
    cnt=lost=0
    for i,L in enumerate(ij):
        for j in L:
            for k in jk[j].intersection(ik[i]):
                A=[P[0][i],P[1][j],P[2][k]]
                cnt+=1
                if fail(T,A):
                    lost+=1
                    if lost<4: print('candidate',n,A)
    print('outside',n, 'same-pair',cnt,'surviving',lost)

def trial(n,tries):
    T=((0,3),(1,5),(2,4))
    rng=random.Random(n)
    def pick(t):
        u=sorted(set(range(n))-set(t))
        rng.shuffle(u)
        return [tuple(sorted(x)) for x in zip(u[::2],u[1::2])]
    cnt=lost=0
    for it in range(tries):
        A=[pick(t) for t in T]
        if any((a in T[i])!=(b in T[i]) for i,j in combinations(range(3),2) for a,b in paths(A[i],A[j])): continue
        cnt+=1
        if fail(T,A):
            lost+=1
            if lost<4: print('candidate',n,A,flush=True)
    print('sample',n,tries,'same-pair',cnt,'surviving',lost,flush=True)
if __name__=='__main__':
    for a in sys.argv[1:] or ['6','8','10']:
        trial(*map(int,a.split(","))) if "," in a else search(int(a))
