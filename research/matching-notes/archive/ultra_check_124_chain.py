"""Independent crossing example and an all-perfect-matching check over Q."""
from collections import Counter
from math import gcd
def instance(m):
    assert m>=2
    L=2*m-1
    sh=[set(range(L)),set(range(L,2*L))]
    E=[(v,v+1) for t in (0,L) for v in range(t,t+L-1)]
    C=set();N=set()
    for i in range(2,m):
        v=(i%2)*L+2*i-3
        N.add(len(E))
        E.extend([(v,v+2),(v+1,v+3)])
    for u in range(0,L,2):
        N.add(len(E));C.add(len(E))
        E.append((u,u+L))
    return E,sh,C,N

def perfects(adj,left):
    if not left:
        yield 0
        return
    u=(left&-left).bit_length()-1
    for v,e in adj[u]:
        if 1<<v&left:
            for tail in perfects(adj,left^(1<<v)^(1<<u)):
                yield tail|(1<<e)

def affdim(F):
    # Sparse elimination over the integers with primitive normalisation.
    B={}
    for f in F[1:]:
        row={j:1 if f>>j&1 else -1 for j in range((f^F[0]).bit_length())
             if (f^F[0])>>j&1}
        while row:
            j=min(row)
            if j not in B:
                B[j]=row
                break
            r=B[j]
            a,b=row[j],r[j]
            row={i:t for i in row.keys()|r.keys()
                 if (t:=b*row.get(i,0)-a*r.get(i,0))}
            if row:
                g=gcd(*row.values())
                row={i:t//g for i,t in row.items()}
    return len(B)

def check(m,show=False):
    E,sh,C,N=instance(m)
    V=sh[0]|sh[1]
    assert len(V)==4*m-2 and len(E)==7*m-8
    assert len({frozenset(e) for e in E})==len(E)
    assert C=={i for i,(v,w) in enumerate(E) if (v in sh[0])!=(w in sh[0])}
    for side in sh:
        seen={min(side)}
        while True:
            old=len(seen)
            for v,w in E:
                if v in side and w in side and seen.intersection((v,w)):seen.update((v,w))
            if len(seen)==old:break
        assert seen==side
    inc=Counter(x for i in N for x in E[i])
    assert set(inc.values())=={1} and len(C&N)==m
    assert V-set(inc)=={2*m,(m%2)*(2*m-1)+2*m-3}
    num={v:i for i,v in enumerate(sorted(V,key=lambda x:(x%(2*m-1),x//(2*m-1))))}
    adj=[[] for _ in V]
    for i,(u,v) in enumerate(E):
        assert u!=v
        adj[num[u]].append((num[v],i));adj[num[v]].append((num[u],i))
    F=list(perfects(adj,(1<<len(V))-1))
    c=sum(1<<i for i in C);covered=0;hist=Counter()
    for f in F:
        assert (f&c).bit_count()==1
        hist[(f&c).bit_length()-min(C)]+=1
        covered|=f
    assert covered==(1<<len(E))-1
    assert all(hist[j]==1<<max(0,m-j-1) for j in range(1,m+1))
    dim=affdim(F)
    b=len(E)-len(V)+1-dim
    assert dim==2*m-3 and b==m-2
    print(m,len(V),len(E),len(F),dim,b,len(C&N))
    if show:
        for j,(u,v) in enumerate(E):
            print(j,u,v,"C" if j in C else "-","N" if j in N else "-")
        print("perfect edge IDs",[sorted(i for i in range(len(E)) if f>>i&1) for f in F])
if __name__=="__main__":
    import sys
    print("m vertices edges perfects dim b Ncross")
    for m in range(2,13):
        check(m,m==4 and "--show" in sys.argv)

