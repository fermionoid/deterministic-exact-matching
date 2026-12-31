"""Enumerate one-hole spectra by deletion and matching recursion on undirected graphs.
Vertices 0 = h, 1..m = left, m+1..2m = right. No imports from primary work.
"""
from functools import lru_cache
from collections import Counter

def chain(t,include):
    m=2*t+1
    E=[(i,m+i,0) for i in range(1,m+1)]
    E.extend((i,m+i+1,1) for i in range(m))
    E.extend((i,m+1,0) for i in range(2,m+1) if include or i!=t+1)
    spectra=[set(range(m)) if include else set(range(m))-{t}]
    spectra.extend([{i} for i in range(1,m+1)])
    spectra.extend(set() for i in range(m))
    return m,E,spectra

def branching(t,include,general):
    short=t-2+include
    D=[]
    m=2
    def new():
        nonlocal m
        m+=1
        return m
    def follow(x,c):
        y=new()
        D.append((x,y,c))
        return y
    def diamonds(x,steps):
        for _ in range(steps):
            y=follow(x,0)
            z=follow(x,1)
            D.append((z,y,0))
            x=y
        return x
    x=diamonds(follow(1,0),short)
    D.append((x,2,0))
    x=1
    for j in range(t+1):
        x=follow(x,1)
        if j==t-1:left=x
    x=diamonds(x,t-1)
    for j in range(t):
        x=follow(x,1)
        if j==0:right=x
    D.append((x,2,1))
    assert m==2+2*short+4*t
    E=[(i,m+i,0) for i in range(1,m+1)]
    E.extend((i,m+j,c) for i,j,c in D)
    E.extend([(2,m+1,1),(0,m+1,0)])
    if general:E.append((0,2,0))
    # Compute the expected sets separately by directed acyclic path recursion.
    prefix=[set() for i in range(m+1)]
    suffix=[set() for i in range(m+1)]
    prefix[1]={0}
    suffix[2]={0}
    for i,j,c in D:prefix[j].update(z+c for z in prefix[i])
    for i,j,c in reversed(D):suffix[i].update(z+c for z in suffix[j])
    assert prefix[2]==suffix[1]
    root=set(range(short+2))|set(range(2*t+3,3*t+3))
    assert root=={0}|{z+1 for z in prefix[2]}
    spectra=[root]+prefix[1:]+(suffix[1:] if general else [set() for i in range(m)])
    assert {i for i,S in enumerate(spectra) if t in S}==(
        {left}|({0} if include else set())|({m+right} if general else set()))
    return m,E,spectra

def actual(m,E):
    n=2*m+1
    adj=[[] for i in range(n)]
    assert len({(min(i,j),max(i,j)) for i,j,c in E})==len(E)
    for i,j,c in E:
        assert i!=j and c in (0,1)
        adj[i].append((j,c))
        adj[j].append((i,c))
    bit=[sum(1<<j for j,c in v) for v in adj]
    @lru_cache(None)
    def pm(U):
        if not U:return 1
        scan=U;best=10**9
        while scan:
            L=scan&-scan
            i=L.bit_length()-1
            d=(bit[i]&U).bit_count()
            if d<best:
                best=d;v=i
                if d<2:break
            scan^=L
        out=0
        for j,c in adj[v]:
            if U>>j&1:out|=pm(U^(1<<j)^(1<<v))<<c
        return out
    full=(1<<n)-1
    masks=[pm(full^(1<<v)) for v in range(n)]
    spectra=[{j for j in range(m+1) if mask>>j&1} for mask in masks]
    D={i for i,s in enumerate(spectra) if s}
    assert D|{j for v in D for j,c in adj[v]}==set(range(n))
    return spectra,max(map(len,adj))

if __name__=='__main__':
    checked=Counter()
    for t in range(2,14):
        for b in (False,True):
            for fam in ('chain','bip','factor'):
                m,E,expected=chain(t,b) if fam=='chain' else branching(t,b,fam=='factor')
                real,degree=actual(m,E)
                assert real==expected
                if fam!='chain':assert degree==3
                if fam=='factor':assert all(real)
                k=sum(t in S for S in real)
                f=min(sum(x<t for x in real[0]),sum(x>t for x in real[0]))
                assert k==1+int(b)+int(fam=='factor') and f==t
                checked[fam,b]+=1
                if t in (5,13):
                    print(fam,'in_B',b,'t',t,'order',2*m+1,'maxdeg',degree,'k,f',k,f)
    print(checked)

