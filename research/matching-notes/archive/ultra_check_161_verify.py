"""Recheck revised signed recovery by enumerating physical subgraph matchings.
Run normally with python3.11 -B. No changes to the submitted files."""
from collections import Counter
from itertools import combinations
from random import Random
from time import perf_counter
import turn_sign as main
from ultra_check_160_search import layouts,terms

stats=Counter()
def check(val,*msg):
    if not val:raise AssertionError(msg)

def pm(word,edges):
    """Every edge has its own physical identity. Enumerate via least unmatched vertex."""
    n=len(word);adj=[[]for _ in word]
    for a,b,v in edges:
        degrees={key[0] for key in v}
        check(degrees in ({0},{1}),'bad edge weight',v)
        blue=bool(next(iter(degrees)))
        check((word[a]==word[b]) if blue else b==a+1)
        adj[a].append((b,1<<word[a] if blue else 0))
    def dfs(free,x):
        if not free:
            yield x
            return
        i=(free&-free).bit_length()-1
        for j,bit in adj[i]:
            if free>>j&1:yield from dfs(free^(1<<i)^(1<<j),x|bit)
    return list(dfs((1<<n)-1,0))

def allowed(word):
    """No Pfaffian arithmetic. Build an unweighted copy with tagged edges."""
    e=[(i,i+1,{(0,):1})for i in range(len(word)-1)]
    d={}
    for i,a in enumerate(word):
        if a in d:e.append((d[a],i,{(1,):1}))
        else:d[a]=i
    return pm(word,e)

def row(xlist,y,r,limit,L):
    A=[[0,0]for _ in range(limit+1)]
    for x in xlist:
        t=x.bit_count()
        if t>limit:continue
        c=L[x^y][1][r//2]
        A[t][0]+=c[0];A[t][1]+=c[1]
    return list(map(tuple,A))

def predict(word,xlist,y,t,bound,L):
    m=len(word)//2
    for r in range(0,min(m,bound)+1,2):
        choices=[x for x in xlist if x.bit_count()==t]
        def ok(S):return any(row(S,y,r,t,L)[t])
        if not ok(choices):continue
        for i in reversed(range(m)):
            avoid=[x for x in choices if not (x>>i&1)]
            if ok(avoid):choices=avoid
            else:
                choices=[x for x in choices if x>>i&1]
                stats['forced']+=1
                if any(any(L[x^y][1][r//2])for x in avoid):
                    stats['nontrivial cancellation']+=1
                if any(a==b==i for a,b in zip(word,word[1:])):
                    stats['parallel forced']+=1
            check(ok(choices))
        check(len(choices)==1)
        return frozenset(i for i in range(m)if choices[0]>>i&1)
    return None

def test(W,f,word,refs,targets,bounds,rmax,sub=False):
    m=len(W)
    check([a for u,v,a in main.orbit(word)]==list(range(m)))
    X=allowed(word)
    L=terms(W,f)
    extract=main._extract
    for y in refs:
        stats['word-ref']+=1
        ref={i for i in range(m) if y>>i&1}
        def watch(n,prefix,edges,limit,r):
            stats['coefficient rows']+=1
            actual=extract(n,prefix,edges,limit,r)
            expected=row(pm(word,edges),y,r,limit,L)
            check(actual==expected,word,y,limit,r,actual,expected)
            return actual
        main._extract=watch
        try:
            for r in range(0,rmax+1,2):
                direct=row(X,y,r,m,L)
                check(main.spectrum(word,r,ref)==direct)
                stats['spectrum']+=1
                if sub:
                    d,prefix,E=main._setup(word,ref,r)
                    for ban in range(1<<len(E)):
                        watch(2*m,prefix,[e for i,e in enumerate(E)if not ban>>i&1],m,r)
                        stats['all ban rows']+=1
            for t in targets:
                for k in bounds:
                    expected=predict(word,X,y,t,m if k is None else k,L)
                    got=main.find(word,t,k,iter(ref))
                    stats['find']+=1
                    check(got==expected,word,y,t,k,got,expected)
                    xlist=[x for x in X if x.bit_count()==t]
                    if k is None or all(L[x^y][0]<=k for x in xlist):
                        check((got is not None)==bool(xlist),'promised',word,y,t,k)
                    elif got is None and xlist:stats['underbound missed']+=1
        finally:main._extract=extract

def old_cases():
    for W,f,t,y in [((0,3,2,1),0,1,1),((0,3,2,1,4),0,1,2),
                    ((0,2,1,4,6,3,5,7),0,2,0),((0,2,3,4,1),30,1,8),
                    ((0,2,4,6,3,5,1,7),0,4,0)]:
        w=[0]*(2*len(W))
        for i,u in enumerate(W):
            v=2*u+((f>>i)&1);w[v]=(i-1)%len(W);w[v^1]=i
        test(W,f,tuple(w),[y],[t],[0,2,None],4)
        ref={i for i in range(len(W))if y>>i&1}
        print('regression',w,t,ref,main.find(w,t,reference=ref),flush=True)
    for w in [(),(1,),(0,1),(0,0,1,1),(1,1,1,1)]:
        try:main.find(w,0)
        except ValueError:pass
        else:raise AssertionError(w)
    for call in [lambda:main.find((0,0),-1),lambda:main.find((0,0),2),
                 lambda:main.find((0,0),0,-1),lambda:main.spectrum((0,0),1),
                 lambda:main.find((0,0),0,reference=[1])]:
        try:call()
        except ValueError:pass
        else:raise AssertionError('did not reject')
    a=('opaque',2**500);b='string';c=42;d=frozenset([2])
    check(main.find((d,a,c,d,b,c,a,b),1,10**60,iter([a,a]))=={d})
    print('boundary OK',stats,flush=True)

if __name__=='__main__':
    start=perf_counter()
    old_cases()
    for m in range(1,5):
        for j,(W,f,word) in enumerate(layouts(m)):
            test(W,f,word,range(1<<m),range(m+1),
                 [0,1,2,None] if m<=3 else [0,None],m,
                 sub=(m<=2 or m==3 and j in (0,3)))
        print('through',m,stats,round(perf_counter()-start,3),flush=True)
    rng=Random(20261214)
    for m in (5,6):
        for _ in range(12):
            W=(0,)+tuple(rng.sample(range(1,m),m-1))
            f=2*rng.randrange(1<<(m-1));word=[0]*(2*m)
            for i,w in enumerate(W):
                k=2*w+((f>>i)&1);word[k]=(i-1)%m;word[k^1]=i
            test(W,f,tuple(word),[rng.randrange(1<<m)],range(m+1),[2],4)
        print('sample',m,stats,round(perf_counter()-start,3),flush=True)

