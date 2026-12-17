"""Compare every one-hole residual query with a fresh maximum flow."""
from random import Random
from collections import Counter,deque
from itertools import combinations
from functools import reduce
from operator import or_

def flow(n,E,S,T):
    A=[set() for _ in range(2*n+2)]
    for j in range(n):
        A[2*j].add(2*j+1)
    for i,j in E:
        A[2*i+1].add(2*j)
    src=2*n
    end=src+1
    for i in S:
        A[src].add(2*i)
    for j in T:
        A[2*j+1].add(end)
    count=0
    while True:
        seen={src:None}
        todo=deque([src])
        while todo and end not in seen:
            v=todo.popleft()
            for u in A[v]:
                if u not in seen:
                    seen[u]=v
                    todo.append(u)
        if end not in seen:
            return count
        count+=1
        u=end
        while u!=src:
            v=seen[u]
            A[v].remove(u)
            A[u].add(v)
            u=v

def reach(A,x,blocked=frozenset()):
    todo=[x]
    reached={x}
    while todo:
        v=todo.pop()
        for u in A[v]:
            if u not in reached and u not in blocked:
                reached.add(u)
                todo.append(u)
    return reached

def test(n,E,P,pi,counter):
    m=len(P)
    S=[p[0] for p in P]
    T=[None]*m
    for i,b in enumerate(pi):
        T[b]=P[i][-1]
    assert all(i<j for i,j in E)
    inside={x:i for i,p in enumerate(P) for x in p}
    occupied={(u,v) for p in P for u,v in zip(p,p[1:])}
    assert occupied<=E and flow(n,E,S,T)==m
    A=[[] for _ in range(2*n)]
    for x in range(n):
        flag=int(x in inside)
        A[2*x+flag].append(2*x+1-flag)
    for i,j in E:
        if (i,j) in occupied:
            A[2*j].append(2*i+1)
        else:
            A[2*i+1].append(2*j)
    R=[]
    for b,t in enumerate(T):
        Z=reach(A,2*t+1)
        R.append({i for i,s in enumerate(S) if 2*s in Z})
        for a in range(m):
            ok=flow(n,E,S[:a]+S[a+1:],T[:b]+T[b+1:])==m-1
            assert ok==(a in R[b]),(E,P,pi,a,b,R)
            counter['queries']+=1
    transfers=[]
    for u,i in inside.items():
        todo=list(A[2*u+1])
        seen=set()
        while todo:
            x=todo.pop()
            if x in seen: continue
            seen.add(x)
            if x//2 in inside:
                if x%2==0 and x//2!=u:
                    j=inside[x//2]
                    if j!=i: transfers.append((2*u+1,x,i,j))
                    else: counter['same-track']+=1
                continue
            todo+=A[x]
    if transfers:
        counter['nontrivial']+=1
        latest=max(z[0] for z in transfers)
        for x,y,i,j in transfers:
            if x!=latest:continue
            assert x<y and R[pi[j]]<=R[pi[i]],(P,E,pi,i,j,R)
            counter['strict' if R[pi[j]]<R[pi[i]] else 'equal']+=1
        if not any(i in R[i] for i in range(m)):
            _,_,i,j=max(transfers)
            a,b=pi[i],pi[j]
            assert flow(n,E,[s for z,s in enumerate(S) if z not in (a,b)],
                         [t for z,t in enumerate(T) if z not in (a,b)])<m-2
            counter['no-diagonal certificate']+=1
    else:
        assert all(len(x)==1 for x in R)
    return R

def same_track():
    P=[[0,3,9],[1,4,5,6,7,10],[2,8,11]]
    E={(a,b) for p in P for a,b in zip(p,p[1:])}|{(3,5),(6,8)}
    R=test(12,E,P,[0,1,2],Counter())
    R2=test(12,E|{(4,7)},P,[0,1,2],Counter())
    assert 2 not in R[0] and 2 in R2[0]
    print('same-track detour',R,'to',R2)

def random_tests():
    rng=Random(7602)
    stats=Counter()
    for a in range(450):
        m=rng.randrange(3,8)
        layout=[i for i in range(m) for _ in range(rng.randrange(1,5))]+[-1]*rng.randrange(6)
        rng.shuffle(layout)
        n=2*m+len(layout)
        P=[[i]+[m+j for j,v in enumerate(layout) if v==i]+[n-m+i] for i in range(m)]
        E={(x,y) for p in P for x,y in zip(p,p[1:])}
        pi=list(range(m))
        rng.shuffle(pi)
        prob=rng.choice([.02,.05,.15,.25])
        E.update((x,y) for x,y in combinations(range(m,n-m),2) if rng.random()<prob)
        test(n,E,P,pi,stats)
    print(dict(stats))

def gadgets():
    for m in range(4,13,2):
        E={(2*i,2*i+1) for i in range(m)}
        E.update((2*i+i%2,2*((i+1)%m)+i%2) for i in range(m))
        S=[2*i for i in range(m)]
        T=[2*((i+1)%m)+1 for i in range(m)]
        freq=Counter()
        for z in range(1<<m):
            I=[i for i in range(m) if z>>i&1]
            ok=flow(2*m,E,[S[i] for i in I],[T[i] for i in I])==len(I)
            assert ok==(len(I)==m or all((z>>(2*i))&3!=3 for i in range(m//2)))
            freq[len(I)]+=int(ok)
        print('two levels',m,sum(freq.values()))
    E={(0,1),(1,2),(2,0)}
    for z in range(8):
        I=[i for i in range(3) if z>>i&1]
        assert (flow(3,E,I,[(i+1)%3 for i in I])==len(I))==(len(I)!=2)
    print('3-cycle violates the extension without acyclicity')

if __name__=='__main__':
    same_track()
    random_tests()
    gadgets()
