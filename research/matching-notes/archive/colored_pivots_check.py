"""Check hidden forest coordinates, the leading piece and every single-color cut.
Python 3.11. Does not implement the general external hitting-set theorem.
"""
from collections import defaultdict
from itertools import product, combinations
from random import Random
from hidden_cube_test import pm,bits
from difference_cover_check import first,parity_poly

def greedy(n,E,J):
    adj=[[] for _ in range(n)]
    D={}
    for i in bits(J):
        a,b,_=E[i]
        reach={a:0};todo=[a]
        while todo:
            v=todo.pop()
            for w,e in adj[v]:
                if w not in reach:
                    todo.append(w)
                    reach[w]=reach[v]|(1<<e)
        if b in reach:D[i]=reach[b]|(1<<i)
        else:
            adj[a].append((b,i));adj[b].append((a,i))
    return D

def phasis(M,D):
    y=M
    for p,H in D.items():
        if M>>p&1:y^=H^(1<<p)
    return y

def GF2rank(p,cut):
    row=defaultdict(set)
    for m in p:row[m&cut].add(m&~cut)
    echelon={}
    for r in row.values():
        while r and max(r) in echelon:r=r^echelon[max(r)]
        if r:echelon[max(r)]=r
    return len(echelon)

def check(n,E,J,F,full_pm,rng,stats):
    D={}
    for H in J:
        d=greedy(n,E,H);D.update(d)
        if any(h&j for h,j in combinations(d.values(),2)):
            stats[1]+=1
    W=sum(J);piv=sum(1<<i for i in D)
    color=[0]*max(1,max((piv&H).bit_count() for H in J))
    for H in J:
        c=list(bits(H&piv));rng.shuffle(c)
        for i,p in enumerate(c):color[i]|=1<<p
    for i in bits(((1<<len(E))-1)^piv):color[rng.randrange(len(color))]|=1<<i
    def cost(y):return sum(E[i][2] for i in bits(y))
    total=cost(F[0])
    groups=defaultdict(set)
    for M in F:
        assert phasis(phasis(M,D),D)==M
        groups[M&~W].add(M)
    coord=set()
    for u,A in groups.items():
        U=[M for M,_ in full_pm if M&~W==u]
        local=[{M&H for M in U} for H in J]
        for H,V in zip(J,local):
            assert len({x&piv for x in V})==len(V)
        cm={u|sum(config) for config in product(*local) if cost(u|sum(config))==total}
        assert cm==A
        b={phasis(x,D)&~piv for x in A}
        assert len(b)==1
        base=b.pop()
        coord.update(base|(M&piv) for M in A)
    p=parity_poly(F)
    q=first(p)
    assert q==first(parity_poly(coord))
    stats[0]+=1
    if len(groups)>1:stats[2]+=1
    for U in color:
        if U.bit_count()>13:continue
        # Other colors at random constants. A direct bound for a fixed pair of degrees.
        k=next(iter(q)).bit_count()
        l=sum(i+1 for i in bits(next(iter(q))))
        A=rng.getrandbits(len(E))|U
        r=set()
        for m in q:
            if m&~A==0:r.symmetric_difference_update((m&U,))
        cut=U
        while True:
            assert GF2rank(r,cut)<=len(groups)*(1+sum(abs(w) for _,_,w in E))*(k+1)*(l+1)
            stats[3]+=1
            if cut==0:break
            cut=(cut-1)&U

if __name__=='__main__':
    rng=Random(4652113)
    stats=[0]*4
    for n in (6,8,10,12):
        for b in range(58):
            E=[(i,i+1,0) for i in range(0,n,2)]
            E+=[(i,j,0 if b%2==0 else rng.randint(-1,2))
               for i,j in combinations(range(n),2) if ((i<n//2)==(j<n//2) and rng.random()<0.62) or rng.random()<0.10]
            rng.shuffle(E)
            J=[sum(1<<i for i,(a,b,_) in enumerate(E) if mini<=a<b<maxi)
               for mini,maxi in [(0,n//2),(n//2,n)]]
            full=list(pm(E,n));groups=defaultdict(list)
            for M,w in full:groups[w].append(M)
            for A in groups.values():
                if len(A)>=2:check(n,E,J,A,full,rng,stats)
    print("layers,overlapping blocks,multiple patterns,color cuts",stats)
