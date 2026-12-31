"""Independent finite checks for hole_width.md. No primary implementation imported."""
from functools import lru_cache
from itertools import product,combinations
from random import Random
from collections import Counter

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def oracle(n,E):
    adj=[[] for v in range(n)]
    for i,j,c in E:
        adj[i].append((j,c))
        adj[j].append((i,c))
    @lru_cache(None)
    def pm(U):
        if U==0:return 1
        i=(U&-U).bit_length()-1
        A=U^(1<<i)
        res=0
        for j,c in adj[i]:
            if (A>>j)&1:res |= pm(A^(1<<j))<<c
        return res
    return adj,pm

def block(n,E,p_list,stats):
    adj,pm=oracle(n,E)
    full=(1<<n)-1
    S=list(bits(pm(full)))
    if len(S)<2:return
    A={0}
    while True:
        B=A|{j for i in A for j,c in adj[i]}
        if B==A:break
        A=B
    if len(A)<n:return
    for i,j,c in E:
        if not pm(full^(1<<i)^(1<<j)):return
    stats['blocks']+=1
    p_list=list(p_list)
    for j in range(n):
        near={i:pm(full^(1<<j)^(1<<i)) for i in range(n) if i!=j}
        D=[v for v,u in near.items() if u]
        assert (set(D)|{i for v in D for i,c in adj[v]})>=set(near)
        for p in p_list:
            table=0
            constants=0
            for v in D:
                g=[p[i]+c for i,c in adj[v]]
                a,b=min(g),max(g)
                # Constant incident value may be forbidden. For every other vertex
                # take the smallest possible fee set covering both extremes.
                if a==b:
                    constants+=1
                    continue
                if a<0 or b>2:break
                if a==0:table|=near[v]
                if b==2:table|=near[v]<<1
            else:
                stats['entries']+=1
                stats['constants']+=int(constants>0)
                lo,hi=S[0]+p[j],S[-1]+p[j]
                assert 0<=lo<hi
                assert all(table>>i&1 for i in range(lo,hi)),(j,E,p,D,S,table)
                if not (table>>hi&1):stats['upper absent']+=1
                if p[j]<0:stats['negative entry potential']+=1
                if p[j]>1:stats['large entry potential']+=1

def blocks():
    stats=Counter()
    for n in (2,4):
        pairs=list(combinations(range(n),2))
        for c in product(range(4),repeat=len(pairs)):
            E=[(i,j,k) for (i,j),u in zip(pairs,c) for k in bits(u)]
            block(n,E,product(range(-1,3),repeat=n),stats)
    print("n=2,4 blocks",stats)
    rng=Random(263)
    stats=Counter()
    for n in (6,8):
        for rep in range(320):
            E=set()
            for _ in range(3+rng.randrange(3)):
                a=list(range(n))
                rng.shuffle(a)
                for i,j in zip(a[::2],a[1::2]):
                    E.add((min(i,j),max(i,j),rng.randrange(2)))
            L=[tuple(rng.randrange(-1,3) for i in range(n)) for _ in range(30)]
            L.extend(tuple(rng.randrange(2) for i in range(n)) for _ in range(30))
            L.extend([(0,)*n,(1,)*n])
            block(n,sorted(E),L,stats)
    print("n=6,8 blocks",stats)

def jump():
    # Each step = (departure at current hole, arrival at next hole).
    pairs=sorted({(p+a,p+b) for p in range(-2,3) for a,b in product(range(2),repeat=2)})
    Ls=[(),(0,),(1,),(0,1)]
    stats=Counter()
    for n in range(3):
        for M in product(pairs,repeat=n):
            for R in range(-2,4):
                outs=[a for a,b in M]+[R]
                ins=[None]+[b for a,b in M]
                deltas=[0]
                for a,b in M:deltas.append(deltas[-1]+a-b)
                mark=deltas[-1]+R
                for fees in product(Ls,repeat=n+1):
                    if not fees[0]:continue
                    table=set()
                    q=0
                    for i,L in enumerate(fees):
                        l,u=sorted((outs[i],ins[i] if i else outs[i]))
                        if L:
                            table.update(deltas[i]+v for v in L)
                            q+=max(0,u-max(L)-1)+max(0,min(L)-l)
                        else:q+=u-l
                    for e in fees[0]:
                        T=set(range(e+1,mark) if mark>e else range(mark,e))
                        miss=T-table
                        assert len(miss)<=q,(M,R,fees,e,q,miss)
                        stats['tested']+=1
                        if len(miss)==q>0:
                            stats['tight up' if mark>e else 'tight down']+=1
                            if mark in miss:stats['includes lower endpoint']+=1
    print("jumps",stats)

def reverse():
    stats=Counter()
    for w in product(range(4),repeat=6):
        E=[(i,j,k) for (i,j),u in zip(combinations(range(4),2),w) for k in bits(u)]
        pm=oracle(4,E)[1]
        S=set(bits(pm(15)))
        if not S:continue
        for r in range(3):
            R=r+1
            ext=E+[(4+i,5+i,int(i%2==0)) for i in range(2*R)]+[(j,4+2*R,0) for j in range(4)]
            n=5+2*R
            full=(1<<n)-1
            adj,m=oracle(n,ext)
            D={v:set(bits(m(full^(1<<v)))) for v in range(n)}
            for i in range(R+1):
                assert D[4+2*i]=={i+s for s in S}
                if i<R:assert not D[5+2*i]
            for i in range(4):assert D[i] and min(D[i])>r
            for u in range(1<<(r+1)):
                T=set(bits(u))
                F={4+2*(r-s) for s in T}
                assert any(v not in F and r in D[v] for v in D)==bool({s for s in S if s<=r}-T)
                stats["tests"]+=1
    print("reverse",stats)
if __name__=='__main__':
    blocks()
    jump()
    reverse()
