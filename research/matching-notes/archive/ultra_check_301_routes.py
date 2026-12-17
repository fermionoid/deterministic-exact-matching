"""Check the path/cycle implication in additive_lift.md line 108.
F={0,3}, M_i=L_iR_i, arc ij is L_i R_j. All art-terminal paths
are enumerated on the undirected augmented graph before contraction.
"""
from fractions import Fraction
from itertools import permutations
n=4
F=(0,3)
arc=[(0,1),(1,2),(2,0),(2,1),(3,2),(1,3),(0,3),(3,0)]
M=[(i,i+n) for i in range(n)]
X=[x for i in F for x in (i,i+n)]
art=[(2*n+i,x) for i,x in enumerate(X)]
N=2*n+len(X)
edges=M+[(i,j+n) for i,j in arc]+art
special=(1,n+2)
def e(u,v):
    return tuple(sorted((u,v)))
adj=[[] for _ in range(N)]
for u,v in edges:
    adj[u].append(v)
    adj[v].append(u)
def extend(path):
    u=path[-1]
    if u>=2*n and len(path)>1:
        yield path
        return
    for v in adj[u]:
        if v not in path and (e(u,v) in M)==(len(path)%2==0):
            yield from extend(path+[v])
paths=[path for i in range(2*n,N) for path in extend([i]) if path[0]<path[-1]]
used={e(i,j) for path in paths for i,j in zip(path,path[1:])}
assert special not in used
cycle=[0,1+n,1,2+n,2,n,0]
assert all(e(u,v) in edges and (e(u,v) in M)==bool(i%2)
           for i,(u,v) in enumerate(zip(cycle,cycle[1:])))
assert len(set(u%n for u in cycle)&set(F))==1
perms=[perm for perm in permutations(range(n))
       if all((i,n+j) in edges for i,j in enumerate(perm))]
assert all(any(perm[i]==j for perm in perms) for i,j in arc)
print('PMs',len(perms),'artificial paths',paths,'cycle',cycle)
def rref(A):
    A=[[Fraction(x) for x in r] for r in A]
    i=0
    for j in range(len(A[0])):
        h=next((h for h in range(i,len(A)) if A[h][j]),None)
        if h is None:
            continue
        A[h],A[i]=A[i],A[h]
        A[i]=[x/A[i][j] for x in A[i]]
        for h in range(len(A)):
            if h!=i and A[h][j]:
                A[h]=[x-A[h][j]*y for x,y in zip(A[h],A[i])]
        i+=1
        if i==len(A):
            break
    return i,A
K=[[0]*(2*n) for _ in range(2*n)]
for w,(u,v) in enumerate(edges[:-len(art)],2):
    K[u][v]=w
    K[v][u]=-w
assert rref(K)[0]==2*n
G=[r[2*n:] for r in rref([row+[-int(i==j) for j in X] for i,row in enumerate(K)])[1]]
G.extend([[int(i==j) for j in X] for i in X])
C=[x+y for x,y in zip(G[special[0]],G[special[1]])]
bad=[]
for i,j in edges:
    if rref([G[i],G[j],C])[0]<3:
        bad.append((i,j))
assert bad==[special] and special not in used
print('dependent pairs on edges mod C',bad,'C',list(map(str,C)))
print('all path edges project to independent pairs')

