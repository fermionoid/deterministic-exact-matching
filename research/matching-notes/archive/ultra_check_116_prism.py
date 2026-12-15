"""Direct complete matching enumeration for the two-cut reduction, no project imports."""
from itertools import combinations, product
from collections import Counter

counts=Counter()

def perfect(n,edges):
    # Unrestricted enumeration, no knowledge of the gadgets or their prices.
    adj=[[] for v in range(n)]
    for i,(u,v) in enumerate(edges):
        adj[u].append((i,1<<v))
        adj[v].append((i,1<<u))
    order=sorted(range(n),key=lambda v:len(adj[v]))
    def enum(left,picked):
        if not left:
            yield picked
            return
        u=next(v for v in order if left>>v&1)
        left^=1<<u
        for i,w in adj[u]:
            if left&w:
                yield from enum(left^w,picked|(1<<i))
    return enum((1<<n)-1,0)

def bitset(it):
    return sum(1<<i for i in it)

def cutmask(E,S):
    return bitset(i for i,(u,v) in enumerate(E) if (u in S)!=(v in S))

def stats(cost,m,a):
    union=0
    inter=(1<<m)-1
    assert min(cost.values())==a and min(x for x in cost.values() if x>a)==a+2
    for M,w in cost.items():
        if w==a:
            union |= M
            inter &= M
    assert union==(1<<m)-1 and inter==0

def graph_check(n,E):
    assert len({tuple(sorted(e)) for e in E})==len(E)
    vertices={0}
    for u,v in E:
        assert 0<=u<n and 0<=v<n and u!=v
    while True:
        nxt=vertices.union(*(set(e) for e in E if vertices.intersection(e)))
        if nxt==vertices:
            break
        vertices=nxt
    assert len(vertices)==n

def run(n,R,expand):
    B=[(i,i+1) for i in range(0,n,2)]
    rset=set(range(n))
    assert set().union(*map(set,R))==rset
    truth=set(perfect(n,B+R))
    redbits=bitset(range(len(B),len(B)+len(R)))
    if not any(M&redbits==M for M in truth):
        counts['no all-red']+=1
    x=n+2*len(R)
    y,z,X,Y,Z=range(x+1,x+6)
    V=x+6
    E=B.copy()
    for j,(u,v) in enumerate(R):
        p=n+2*j
        E.extend([(p,p+1),(u,p),(v,p+1)])
    E.extend((u,x) for u in range(n))
    E.extend((u,y) for u in range(n,x))
    E.extend([(x,y),(y,z),(z,x),(X,Y),(Y,Z),(Z,X),(x,X),(y,Y),(z,Z)])
    graph_check(V,E)
    S=set(range(n,x))|{y}
    T={X,Y,Z}
    A,C=cutmask(E,S),cutmask(E,T)
    assert len(S)%2 and not S&T and bin(C).count('1')==3
    assert (A&C)==(1<<(len(E)-2))
    pc=lambda z:bin(z).count('1')
    cost={M:2*pc(M&A)+pc(M&C) for M in perfect(V,E)}
    stats(cost,len(E),3)
    layer=[]
    for M,val in cost.items():
        if val%4!=1:
            continue
        assert M&C==C
        projected=M&((1<<len(B))-1)
        for j in range(len(R)):
            pattern=(M>>(len(B)+3*j))&7
            assert pattern in (1,6)
            if pattern==6:
                projected|=1<<(len(B)+j)
        assert val==4*pc(redbits&projected)+5
        layer.append(projected)
    assert sorted(layer)==sorted(truth)
    counts['graphs']+=1
    counts['PM']+=len(cost)
    counts['layer PM']+=len(layer)
    if not expand:
        return
    D=[]
    odd=[]
    even=[]
    red=0
    N=V
    for i,(u,v) in enumerate(E):
        c=2*((A>>i)&1)+((C>>i)&1)
        length=max(2*c-1,1)
        nodes=[u]+list(range(N,N+length-1))+[v]
        N+=length-1
        odd.append(bitset(range(len(D),len(D)+length,2)))
        even.append(bitset(range(len(D)+1,len(D)+length,2)))
        if c:
            red|=odd[-1]
        D.extend(zip(nodes,nodes[1:]))
    graph_check(N,D)
    new={M:pc(red&M) for M in perfect(N,D)}
    stats(new,len(D),3)
    lifted={sum(odd[i] if M>>i&1 else even[i] for i in range(len(E))):val
            for M,val in cost.items()}
    assert len(new)==len(cost) and new==lifted
    counts['expanded graphs']+=1
    counts['expanded PM']+=len(new)
    counts['largest expanded n']=max(counts['largest expanded n'],N)

if __name__=='__main__':
    for n in (4,6):
        choices=[(u,v) for u,v in combinations(range(n),2) if u//2!=v//2]
        for z in product(range(3 if n==4 else 2),repeat=len(choices)):
            R=[e if t==1 else e[::-1] for e,t in zip(choices,z) if t]
            if len(set().union(*map(set,R)))==n:
                run(n,R,n==4 or sum(z) in (3,12) or counts['graphs']%101==0)
        print(n,dict(counts))


def shifted_target():
    R=[(0,2),(1,3)]
    B=[(0,1),(2,3)]
    E=B+[(4,5),(0,4),(2,5),(6,7),(1,6),(3,7)]
    E+=[(u,8) for u in range(4)]+[(u,9) for u in range(4,8)]
    E+=[(8,9),(9,10),(10,8),(11,12),(12,13),(13,11),(8,11),(9,12),(10,13)]
    A=cutmask(E,{4,5,6,7,9})
    C=cutmask(E,{11,12,13})
    pc=lambda z:bin(z).count('1')
    assert {pc(M&12) for M in perfect(4,B+R)}=={0,2}
    cost={M:2*pc(M&A)+pc(M&C) for M in perfect(14,E)}
    assert 9 not in cost.values() and cost[bitset([6,7,8,12,4,24,19])]==7
    print('wrong 4r+3, costs',sorted(Counter(cost.values()).items()))

if __name__=='__main__':
    shifted_target()
