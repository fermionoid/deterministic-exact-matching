from check_jacobian import counts,ranks
from itertools import combinations
from collections import Counter

def probe(n,E,ret=False):
    A=set()
    N=[[[] for i in range(n)] for c in (0,1)]
    for i,j,c in E:
        if i>j:i,j=j,i
        N[c][i].append(j)
        N[c][j].append(i)
        A.add((i,j,c))
    used={}
    def visit(b):
        if b in seen:return False
        seen.add(b)
        i,j,c=b
        for y,z in [(i,j),(j,i)]:
            for a in N[c][z]:
                if (a,y) not in used or visit(used[a,y]):
                    used[a,y]=b
                    return True
        return False
    bad=0
    for i,j in combinations(range(n),2):
        for c in (0,1):
            b=i,j,c
            if b in A:continue
            seen=set()
            if not visit(b):
                if ret:return seen
                bad+=1
    return bad

def make(n,r,extras=(),eo=()):
    L=3*n+2
    N=L+n+1
    h=n+1;T=h+r
    v=2*n+1
    old=[(i,i+1,1-i%2) for i in range(2*n)]
    new=[(v+i,v+i+1,1-i%2) for i in range(2*L)]
    ex=[]
    for k in range(N+1):
        if k==T:continue
        d=max(0,k-n) if k<T else min(k,L+1)
        j=min(d,L)
        ex.append((2*(k-d),v+2*j,d-j))
    return 2*N,T,old+new+ex+[(w,v+2*h,c) for w,c in [(0,0),(2*n,1)]+list(eo)]+list(extras)

if __name__=='__main__':
    for n in range(1,5):
        stats=Counter()
        for r in range(1,n+1):
            N,T,E=make(n,r)
            print(n,r,'pure',probe(N,E),probe(N,E,1),flush=True)
            for k in range(1,3):
                for U in combinations([(i,j,c) for i,j in combinations(range(2*n+1),2)
                        for c in (0,1) if j!=i+1 or c==i%2],k):
                    N,T,E=make(n,r,U)
                    y=bool(counts(N,E)[T])
                    a=probe(N,E)
                    stats[y,a]+=1
                    if not y and not a and stats[y,a]==1:print('failure',n,r,U,flush=True)
        print(stats,flush=True)
