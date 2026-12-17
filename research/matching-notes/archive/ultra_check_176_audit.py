"""Finite sanity checks for the four-position obstruction, using standard Python."""
from itertools import combinations
from collections import Counter
from functools import lru_cache


def mod4():
    a=[[0]*10 for _ in range(10)]
    def add(i,j,c,s):
        x,y=2*i+c,2*j+c
        a[x][y]=s
        a[y][x]=-s
    for i in range(1,5):
        for c in range(2):add(0,i,c,1)
    add(1,2,0,1)
    add(2,3,0,-1)
    add(3,4,0,1)
    add(1,3,1,1)
    add(1,4,1,1)
    add(2,4,1,1)
    @lru_cache(None)
    def pf(ids):
        if not ids:return 1
        return sum((-1)**(j+1)*a[ids[0]][ids[j]]*pf(ids[1:j]+ids[j+1:])
                   for j in range(1,len(ids)))
    out={}
    for mask in range(32):
        S=tuple(i for i in range(5) if mask>>i&1)
        P=pf(tuple(t for i in S for t in (2*i,2*i+1)))
        if P:
            assert (len(S)-2*(0 in S))%4==0
            out[S]=P
    assert set(out)=={(),(1,2,3,4)}|{(0,i) for i in range(1,5)}
    print('q=4 nonzero',out)


def local(n):
    # Color 0 denotes a zero block. Nonzero colors denote distinct lines.
    adj=[[0]*n for _ in range(n)]
    edges=[(i,j) for j in range(n) for i in range(j)]
    count=Counter()
    def colors(t):
        if t==len(edges):
            count['no rainbow']+=1
            for vertices in combinations(range(n),4):
                sub=Counter(adj[i][j] for i,j in combinations(vertices,2))
                if 0 in sub or sorted(sub.values())!=[3,3]:continue
                c=next(iter(sub))
                deg=[sum(adj[i][j]==c for j in vertices if j!=i)for i in vertices]
                if sorted(deg)==[1,1,2,2]:return
            count['after P4 test']+=1
            connected=0
            for c in [1,2,3]:
                seen={0}
                for _ in range(n):
                    seen|={j for i in seen for j in range(n) if adj[i][j]==c}
                connected+=len(seen)==n
            assert connected<=1
            # Some i,j and a direction c annihilated at both. Non-c
            # interactions must be identical by the triangle condition.
            assert any(adj[i][j] in (0,c) and all(
                    adj[k][i]==adj[k][j] or
                    {adj[k][i],adj[k][j]}<={0,c} for k in range(n) if k not in (i,j))
                    for i,j in edges for c in (1,2,3))
            return
        i,j=edges[t]
        for c in range(4):
            if any(len({adj[h][i],adj[h][j],c})==3 for h in range(i)):continue
            adj[i][j]=adj[j][i]=c
            colors(t+1)
    colors(0)
    print('n',n,dict(count))


if __name__=='__main__':
    mod4()
    for n in range(2,6):local(n)

