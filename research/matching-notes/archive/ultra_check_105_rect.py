"""Proof stress test for a single payable step. Check zero/one networks
of a small type, with zero SCCs and shared relay vertices. No variable values.
"""
from itertools import combinations,product
from collections import Counter
from random import Random
rnd=Random(1051)
def audit(n,Y,free,paid):
    R=[1<<u for u in range(n)]
    for i,j in free:R[i]|=1<<j
    for v in range(n):
        for u in range(n):
            if R[u]>>v&1:R[u]|=R[v]
    if any(R[j]>>i&1 for i,j in paid):return None
    if any(R[i]&Y!=1<<i for i in range(n) if 1<<i&Y):return None
    H=[0]*n
    for i,j in paid:
        for u in range(n):
            if R[u]>>i&1:H[u]|=R[j]
    def incoming(A,v):
        return sum(1<<i for i in range(n) if A[i]>>v&1)&Y
    stat=Counter()
    for w in range(n):
        if not Y>>w&1:continue
        for t in range(n):
            if not H[w]>>t&1 or not Y>>t&1:continue
            stat['pairs']+=1
            # Stripped layer path by BFS. Check each derivative has one layer only.
            todo=[(w,0)]
            prev={(w,0):None}
            for u,l in todo:
                for a,b,c in [(i,j,0) for i,j in free]+[(i,j,1) for i,j in paid]:
                    if u==a and l+c<=1 and (b,l+c) not in prev:
                        todo.append((b,l+c));prev[b,l+c]=(u,l)
            path=[(t,1)]
            while prev[path[-1]] is not None:path.append(prev[path[-1]])
            path.reverse()
            while path[1][1]==0 and R[path[1][0]]>>w&1:path.pop(0)
            while path[-2][1]==1 and R[t]>>path[-2][0]&1:path.pop()
            assert len(path)>=2
            assert incoming(R,path[0][0])==1<<w and R[path[-1][0]]&Y==1<<t
            for (u,l),(v,r) in zip(path,path[1:]):
                I=incoming((R,H)[l],u)
                J=(H,R)[r][v]&Y
                assert I and J and not I&J
                if l==r:
                    assert not incoming((H,R)[l],u) or not ((R,H)[r][v]&Y)
                    stat['single-use free']+=1
                else:stat['single-use paid']+=1
    for u,v in free:
        if incoming(R,u) and H[v]&Y and incoming(H,u) and R[v]&Y:
            assert incoming(R,u)==R[v]&Y
            stat['double-use free']+=1
    return stat
if __name__=="__main__":
    totals=Counter()
    for _ in range(600):
        n=18;Y=7
        F={(i,i+3) for i in range(3)}|{(i+3,i) for i in range(3)}
        # Three distinguished free components, each with a private return.
        for u in range(n):
            for v in range(n):
                if u<6 and 6<=v<9 or 9<=u<12 and v<6:
                    if rnd.random()<.22:F.add((u,v))
        F.update((i,12+i) for i in range(3))
        F.update((15+i,i) for i in range(3))
        A={(12+i,15+j) for i,j in product(range(3),repeat=2) if i!=j}
        for _ in range(10):
            a,b=rnd.randrange(9),rnd.choice([0,1,2,3,4,5,9,10,11])
            if audit(n,Y,F,A|{(a,b)}) is not None:A.add((a,b))
        vals=audit(n,Y,F,A)
        assert vals and vals['pairs']==6
        totals.update(vals)
    print(totals)

