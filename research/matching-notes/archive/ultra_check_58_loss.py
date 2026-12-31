"""Finite-field lower witnesses for the loss of left pairs, with nonunique internal F.
Each calculation re-eliminates from the displayed physical graph.
"""
from itertools import combinations
from collections import Counter
p=1000003
def subsets(n,m):
    for k in range(m+1):yield from combinations(range(n),k)
def rank(rows):
    basis={}
    for row in rows:
        w=row[:]
        for i in range(len(w)):
            z=w[i]%p
            if not z:continue
            if i not in basis:
                a=pow(z,-1,p)
                basis[i]=[v*a%p for v in w]
                break
            w=[(u-z*v)%p for u,v in zip(w,basis[i])]
    return len(basis)
def graph(c):
    n=7*c+8;s=n+c;t=2*c+1
    u=12*c;R=(n+2*c)*t
    N=u+R+2*s
    A=[[0]*N for _ in range(N)]
    def insert(v,w,b=1):
        assert A[v][w]==0
        A[v][w]=b;A[w][v]=-b
    def group(j):return range(u+j*t,u+(j+1)*t)
    L=u+R
    # Modules of length 4. External input at 0, output at 3. F=01,23.
    for j in range(3*c):
        q=4*j
        for a,b in [(0,1),(1,2),(2,3),(0,3)]:insert(q+a,q+b)
    for j in range(c):
        for a in [0,1]:
            q=4*(c+2*j+a)
            insert(4*j+3,q,2)
            for r in group(2*j+a):insert(q+3,r,2)
            insert(L+2*j+a,q)
    for i in range(n):
        x=L+2*(c+i)
        for r in group(2*c+i):insert(x,r)
        for j in range(c):insert(x+1,4*j,(i+1)**j)
    def schur(deleted):
        keep=[i for i in range(u) if i//2 not in deleted]
        B=[[A[v][w]%p for w in keep]+A[v][u:L] for v in keep+list(range(L,N))]
        for i in range(len(keep)):
            j=next(j for j in range(i,len(keep)) if B[j][i]%p)
            B[i],B[j]=B[j],B[i]
            z=pow(B[i][i],-1,p)
            B[i]=[a*z%p for a in B[i]]
            for j in range(i+1,len(B)):
                z=B[j][i]%p
                if z:B[j]=[(x-z*y)%p for x,y in zip(B[j],B[i])]
        return [row[len(keep):] for row in B[len(keep):]]
    G=schur(())
    assert rank(G)==s+c
    for I in combinations(range(s),c):
        assert rank([G[2*i+a] for i in I for a in [0,1]])==2*c
    costs=Counter()
    for deleted in subsets(u//2,c):
        H=schur(deleted)
        both=[]
        for i in range(s):
            a,b=[{j for j,x in enumerate(row) if x%p} for row in H[2*i:2*i+2]]
            # Any further removal of <= 2c right endpoints preserves both nonempty supports.
            assert not a&b
            assert all(not z or len(z)>2*c for z in (a,b))
            if a and b:both.append(i)
        costs[len(both)]+=1
        if len(both)<=6*c:
            assert both==list(range(c))
            assert {j//2 for j in deleted}==set(range(c))
    assert min(costs)==c
    print('c',c,'s',s,'|U|',u,'|R|',R,'deletions',sum(costs.values()),
          'rank2 left pairs -> count',dict(sorted(costs.items())))
if __name__=='__main__':
    for c in (1,2):graph(c)

