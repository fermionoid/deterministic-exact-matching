"""Straight matching enumeration with physical edge IDs. No algebra package."""
from itertools import combinations
from collections import Counter
from math import comb

def check(n,edges,marks,target,complement):
    assert len(set((i,j) for i,j,c in edges))==len(edges)
    assert all(i<n<=j<2*n and c in (0,1) for i,j,c in edges)
    adj=[[] for _ in range(n)]
    for j,(a,b,t) in enumerate(edges):adj[a].append((b,j,t))
    counts=Counter()
    seen=set()
    projected=Counter()
    def visit(i,t,used,M):
        if i==n:
            counts[t]+=1
            if t==target:
                seen.update(M)
                S=tuple(j for j,e in enumerate(marks) if (e in M)!=complement)
                projected[S]+=1
            return
        for v,e,c in adj[i]:
            if not used>>v&1:visit(i+1,t+c,used|(1<<v),M+[e])
    visit(0,0,0,[])
    assert seen==set(range(len(edges)))
    assert projected==Counter([()]+list(combinations(range(6),4)))
    print('vertices',2*n,'edges',len(edges),'red spectrum',sorted(counts.items()),
          'projected',dict(Counter(map(len,projected.keys()))))
    return projected

def rings():
    n=16
    E=[];marks=[]
    for i in range(0,12,2):
        marks.append(len(E))
        E.extend([(i,n+i,1),(i+1,n+i+1,0),(i,n+i+1,0),(i+1,n+i,0)])
    for i in range(4):
        E.extend([(12+i,n+12+i,1),(12+i,n+12+(i+1)%4,0)])
    return check(n,E,marks,4,False)

def connected():
    # Labels 0..5 for the six marked positions, and 6,7,8 for A,B,C.
    n=9
    E=[(i,n+i,int(i>=6))for i in range(n)]
    E.extend([(6,n+7,0),(7,n+8,0)])
    E.extend((8,n+i,0)for i in range(3))
    E.extend((i,n+6,0)for i in range(3,6))
    E.extend((i,n+j,1)for i,j in combinations(range(6),2) if j-i<=3)
    verts={0}
    for _ in range(2*n):
        for u,v,_ in E:
            if u in verts or v in verts:verts.update([u,v])
    assert len(verts)==2*n
    return check(n,E,list(range(6)),3,True)

if __name__=='__main__':
    assert rings()==connected()
    for t in range(4):
        print("zero pairs",t,"complete triples",comb(6,3)-4*t,
              "max blockers",2*(6-2*t))

