"""Round 180. An implicit word, with independent tests of its deletion layer.
Use plain Python 3.11 without -O. No imports from the main project.
"""
from collections import defaultdict,Counter
from itertools import permutations
from math import factorial

def sizes(h):
    assert h>=1
    n=1<<h
    d=(2*h+1)*n
    F=2*d+3
    U=(2*F+3)*(n//2)
    m=n*(F+2)+2*h*n*U
    return n,d,F,U,m

def parts(h):
    """Yield explicit core positions (letter, H/T) and implicit guards (integer lengths)."""
    n,d,F,U,m=sizes(h)
    for i in range(n):
        yield ('R',i,0,0),'H'
        yield ('C',i,0,0),'T'
        yield F
    for a in range(h):
        W=U>>a
        for i in range(n):
            for p in range(1<<a):
                def child(b):
                    k=2*p+b
                    return ('R',i,a+1,k) if a<h-1 else ('M',i,k)
                yield child(0),'H'
                yield ('R',i,a,p),'T'
                yield child(1),'H'
                yield F
                yield ('D',i,a,p),'T'
                yield W-F-3
    for a in reversed(range(h)):
        W=U>>a
        for j in range(n):
            for p in range(1<<a):
                def child(b):
                    k=2*p+b
                    return ('C',j,a+1,k) if a<h-1 else ('M',k,j)
                yield ('D',j,a,p),'H'
                yield F
                yield child(0),'T'
                yield ('C',j,a,p),'H'
                yield child(1),'T'
                yield W-F-int(a>0)

def compressed(h):
    n,d,F,U,m=sizes(h)
    first={}; orient={}; graph=defaultdict(list)
    num=0;pos=0;guards=0;last=None
    for token in parts(h):
        if type(token)==int:
            assert token>=F
            num+=token;pos+=2*token;guards+=token
            last=None
            continue
        v,side=token
        assert side==('H' if pos%2==0 else 'T')
        if last is not None:
            u,other=last
            assert u!=v and other!=side
            if other=='T': graph[u].append(v)
            else: graph[v].append(u)
        last=token;pos+=1
        if v not in first:
            num+=1;first[v]=num;orient[v]=side
        else:
            assert orient.pop(v)!=side
    assert not orient and pos==2*m and num==m==len(first)+guards
    assert len(first)==4*n*n-3*n
    # Compare the actual compressed first occurrence order to the claimed formulas.
    for i in range(n):
        assert first['R',i,0,0]==i*(F+2)+1
        assert first['C',i,0,0]==i*(F+2)+2
        assert graph['C',i,0,0]==[('R',i,0,0)]
        for j in range(n):
            v=('R',i,0,0)
            for a in range(h):
                b=(j>>(h-1-a))&1;p=j>>(h-a)
                u=graph[v][b]
                assert first[u]==1+n*(F+2)+a*n*U+i*U+p*(U>>a)+b
                v=u
            assert v==('M',i,j)
            for a in reversed(range(h)):
                v,=graph[v]
                p=i>>(h-a)
                assert v==('C',j,a,p)
                if a:
                    assert first[v]==1+n*(F+2)+(2*h-1-a)*n*U+j*U+p*(U>>a)+F
    return first,graph

def word(h):
    """Stream the actual positive integer letter word. Its length is 2m."""
    seen={};num=0
    for token in parts(h):
        if type(token)==int:
            # Position E_i holds guard letter i, O_i holds guard letter i-1.
            # Renumber guard letters in order of first occurrence.
            L=token
            def label(i):
                return num+(1 if i==0 else 2 if i==L-1 else i+2)
            for i in range(L):
                yield label(i)
                yield label((i-1)%L)
            num+=L
        else:
            v,_=token
            if v not in seen:
                num+=1;seen[v]=num
            yield seen[v]
    assert num==sizes(h)[-1]

def cycles_of_word(h):
    # Use the actual whole word, including all guards and joining arcs.
    n,d,F,U,m=sizes(h)
    w=list(word(h))
    assert len(w)==2*m
    assert list(dict.fromkeys(w))==list(range(1,m+1))
    assert set(w[::2])==set(w[1::2])==set(range(1,m+1))
    assert all(a!=b for a,b in zip(w,w[1:]))
    graph=defaultdict(list)
    for k,(x,y) in enumerate(zip(w,w[1:])):
        if k%2==0:graph[y].append(x)
        else:graph[x].append(y)
    # For h<=2 enumerate all simple directed cycles up to d, then all packings.
    out=[]
    rev=defaultdict(list)
    for a,targets in graph.items():
        for b in targets:rev[b].append(a)
    def visit(src,path):
        for y in graph[path[-1]]:
            if y==src:out.append(frozenset(path))
            elif y>src and len(path)+back.get(y,d)<=d and y not in path:visit(src,path+[y])
    for v in range(1,m+1):
        back={v:0};queue=[v]
        for y in queue:
            if back[y]<d:
                for x in rev[y]:
                    if x>v and x not in back:
                        queue.append(x);back[x]=back[y]+1
        visit(v,[v])
    packs=[]
    def pack(U,k):
        if len(U)==d:packs.append(U);return
        for j in range(k,len(out)):
            if len(out[j])+len(U)<=d and out[j].isdisjoint(U):
                pack(U|out[j],j+1)
    pack(frozenset(),0)
    assert len(set(packs))==len(packs)==factorial(n)
    return w,set(packs)

def crossing(w,deleted):
    # An active label of higher first-occurrence index began later.
    parity=0;alive=0
    for x in w:
        if x in deleted:continue
        if alive>>x&1:parity^=(alive>>(x+1)).bit_count()&1
        alive^=1<<x
    assert alive==0
    return (-1)**parity

def sign(p):
    return (-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])

def direct(h):
    n,d,F,U,m=sizes(h)
    first,G=compressed(h)
    w,packs=cycles_of_word(h)
    ratios=Counter()
    for perm in permutations(range(n)):
        D=set()
        for i,j in enumerate(perm):
            v=('R',i,0,0)
            D.add(first[v])
            for a in range(h):
                v=G[v][(j>>(h-1-a))&1];D.add(first[v])
            for a in range(h):
                v,=G[v];D.add(first[v])
        assert len(D)==d
        packs.remove(frozenset(D))
        ratios[sign(perm)*crossing(w,D)]+=1
    assert not packs and len(ratios)==1
    print('actual word',h,'solutions and sign ratio',ratios)

if __name__=='__main__':
    for h in (1,2):direct(h)
    for h,s in ((5,1),(8,2)):
        n,d,F,U,m=sizes(h)
        b=(s*h+1)*(s*(h-1)+1)
        assert b<n
        first,G=compressed(h)
        print('h n d F U m t rank_bound',h,n,d,F,U,m,m-d,b,
              'non-guard letters',len(first))

