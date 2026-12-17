from functools import lru_cache
from itertools import combinations
def build(n):
    pair={k:2*j for j,k in enumerate(combinations(range(n),2))}
    h=len(pair)*2
    E=[(k,k+1,0) for k in pair.values()]
    for i in range(n):
        p=h+2*i; L=0
        for j in reversed(range(n)):
            if j==i:continue
            v=pair[tuple(sorted((i,j)))]
            target=int(i>j)
            E.append((p,v,(target-L)%3))
            L=target;p=v+1
        E.append((p,h+2*i+1,(1-L)%3))
    return h,E
def stats(n,h,E,verb=True):
    N=h+2*n
    G=[[] for _ in range(N)]
    for a,b,c in E:G[a].append((b,c));G[b].append((a,c))
    @lru_cache(None)
    def pm(s):
        if not s:return (1,0,0)
        i=(s&-s).bit_length()-1
        ans=[0]*3
        for j,c in G[i]:
            if s>>j&1:
                for k,num in enumerate(pm(s^(1<<i)^(1<<j))):
                    ans[(k+c)%3]+=num
        return tuple(ans)
    def aug(S):return pm(((1<<h)-1)|sum(1<<(h+i) for i in S))
    assert aug([])[1:]==(0,0)
    diag=[aug([2*i,2*i+1]) for i in range(n)]
    assert all(c[1]>0 for c in diag)
    for i,j in combinations(range(n),2):
        assert aug([2*i,2*j+1])[1:]==(0,0)
    T=[(k,aug([2*i+j for i in k for j in (0,1)])) for l in range(n+1)for k in combinations(range(n),l)]
    if verb:print(n,'internal',aug([]),'sum',tuple(sum(a[b] for k,a in T) for b in range(3)),'bad',[(k,a) for k,a in T if a[2]][:4])
    return not any(a[2]for k,a in T)
if __name__=='__main__':
    for n in range(2,8):stats(n,*build(n))

def duplicate(n,h,E):
    def twin(v):
        return v if v<h else h+4*n-1-(v-h)
    return h,E+[(twin(a),twin(b),c)for a,b,c in E if a>=h or b>=h]
if __name__=='__main__':
    for n in range(2,5):stats(2*n,*duplicate(n,*build(n)))


def four():
    order=('231','320','031','012')
    kind={(i,j):int(t)for (i,j),t in zip(combinations(range(4),2),'011010')}
    base={k:2*i for i,k in enumerate(kind)}
    E=[(u,u+1,0)for u in base.values()]
    for i,A in enumerate(order):
        a=12+2*i;l=0
        for j in map(int,A):
            p=tuple(sorted((i,j)))
            k=kind[p]
            b=base[p]+int(i>j and k>0)
            L=int(i>j and k==0)
            E.append((a,b,(L-l)%3));a=b^1;l=L
        E.append((a,13+2*i,(1-l)%3))
    return 12,E
if __name__=='__main__':
    h,E=duplicate(4,*four())
    print('eight',h,E)
    assert stats(8,h,E)

def fans(h,E):
    def new(v):return 4*(v//2)+2+(v%2) if v<h else v+h
    edges=[(new(a),new(b),c) for a,b,c in E]
    for i in range(0,h,2):
        edges.extend([(new(i),2*i,0),(2*i,2*i+1,0),(2*i+1,new(i+1),0)])
    return 2*h,edges
if __name__=='__main__':
    assert stats(8,*fans(h,E))
