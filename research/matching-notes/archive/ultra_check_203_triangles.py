"""Independent exact matching spectrum and deletion checks, using vertex masks."""
from functools import lru_cache
from collections import defaultdict


def build(k):
    assert k>=3
    E={}
    def add(a,b,red=0):
        edge=frozenset((a,b))
        assert len(edge)==2 and edge not in E
        E[edge]=red
    tri={}
    for side in (0,1):
        for i in range(k):
            p,l,r=[(side,i,t) for t in ('p','l','r')]
            tri[side,i]=(p,l,r)
            add(p,l)
            add(l,r)
            add(r,p)
            add(l,(side,max(0,i-1),'slot'))
            add(r,(side,min(i,k-2),'slot'))
    for j in range(k-1):
        add((0,j,'slot'),(1,j,'slot'))
    for i in range(k):
        add((0,i,'p'),(1,i,'p'),1)
    path=[(0,0,'p')]+[('inner',i) for i in range(2*k)]+[(1,0,'p')]
    for h,(a,b) in enumerate(zip(path,path[1:])):
        add(a,b,h%2)
    # Split the ports first and put their two triangle incidences together.
    for t,indices in [('p',[0]),('slot',[0,k-2])]:
        for i in indices:
            for side in (0,1):
                p=(side,i,t)
                nbr=[next(iter(edge-{p})) for edge in E if p in edge]
                assert len(nbr)==4
                if t=='p':
                    nbr.sort(key=lambda a:a not in tri[side,i])
                else:
                    nbr.sort(key=repr)
                new=('new',side,i,t)
                mid=('mid',side,i,t)
                for a in nbr[2:]:
                    red=E.pop(frozenset((a,p)))
                    add(new,a,red)
                add(p,mid)
                add(mid,new)
    nodes=list(set().union(*E))
    n=len(nodes)
    assert n==10*k+10 and len(E)==14*k+12
    ids={a:i for i,a in enumerate(nodes)}
    graph=[{} for i in nodes]
    for (a,b),red in E.items():
        x,y=ids[a],ids[b]
        graph[x][y]=graph[y][x]=red
    assert max(map(len,graph))==3
    seen={0}
    while True:
        tmp=seen.union(*(graph[t] for t in seen))
        if seen==tmp:
            break
        seen=tmp
    assert len(seen)==n
    blocks=[]
    for i in range(k):
        mask=0
        for side in (0,1):
            a,b,c=tri[side,i]
            for x,y in [(a,b),(b,c),(c,a)]:
                assert E[frozenset((x,y))]==0
                mask|=1<<ids[x]
        assert mask.bit_count()==6
        blocks.append(mask)
    return graph,blocks


def verify(k):
    G,blocks=build(k)
    n=len(G)
    full=(1<<n)-1
    adj=[sum(1<<w for w in G[v]) for v in range(n)]
    @lru_cache(None)
    def spectrum(S):
        if not S:
            return 1
        T=S
        least=4
        while T:
            bit=T&-T
            u=bit.bit_length()-1
            a=(adj[u]&S).bit_count()
            if not a:return 0
            if a<least:least=a;v=u
            if least==1:break
            T^=bit
        ans=0
        for w,red in G[v].items():
            if S>>w&1:
                ans|=spectrum(S^(1<<v)^(1<<w))<<red
        return ans

    values=spectrum(full)
    assert values==((1<<(2*k+1))-1)^(1<<k)
    for i in range(n):
        for j in G[i]:
            if i<j:
                assert spectrum(full^(1<<i)^(1<<j))
    for S in range(1,1<<k):
        removed=sum(mask for i,mask in enumerate(blocks) if (S>>i)&1)
        assert spectrum(full^removed)>>k&1
    print(k,n,sum(map(len,G))//2,[r for r in range(2*k+1) if values>>r&1],
          "active sets",(1<<k)-1)
    spectrum.cache_clear()


if __name__=="__main__":
    for k in range(3,9):
        verify(k)

