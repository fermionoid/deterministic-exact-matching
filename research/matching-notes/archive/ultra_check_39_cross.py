"""Check trace concatenation and small symbolic word states via direct assignment enumeration."""
from ultra_check_39_six import single,merge,flip,node,base,close
from itertools import product
from functools import lru_cache
from collections import Counter

encode={():0,(1,1):3,(1,-1):1,(-1,1):4,(-1,-1):2}
def traces(seq,cyclic=False):
    T=[]
    for label in range(3):
        U=[s for c,s in seq if c==label]
        if any(x==y for x,y in zip(U,U[1:])):return None
        if cyclic and U and U[0]==U[-1]:return None
        T.append(encode[(U[0],U[-1]) if U else ()])
    return tuple(T)

def check_merges():
    words=[(),(1,),(-1,),(1,-1),(-1,1)]
    symbols=[sum((tuple((i,s) for s in block) for i,block in enumerate(parts)),())
             for parts in product(words,repeat=3)]
    for p in symbols:
        assert traces([(i,-s) for i,s in p])==flip(traces(p))
        for q in symbols:assert merge(traces(p),traces(q))==traces(p+q)

@lru_cache(None)
def expressions(n):
    if not n:return [(None,0)]
    out=[]
    for i in range(n):
        for j in range(n-i):
            for (a,A),(b,B),(c,C) in product(expressions(i),expressions(j),expressions(n-1-i-j)):
                for mark in (0,1):
                    if 1<=A+B+C+mark<=2:out.append(((a,b,c,mark),A+B+C+mark))
    return out

def check(T,cv):
    real=[];ports=[];counter=[1]
    def generate(E,root):
        if E is None:return [root],base
        a,b,c,marked=E
        i=counter[0];counter[0]+=1
        j=-i if marked else i
        x,X=generate(a,i);y,Y=generate(b,root);z,Z=generate(c,j)
        if marked:ports.extend([i,j])
        else:real.append(i)
        return x+y+z,node(X,Y,Z,marked)
    W,D=generate(T,0)
    signs=[(-1)**i for i in range(len(W))]
    assert D[0]==signs[W.index(0)]
    labels={}
    direct=set()
    closed=set()
    for p in product(range(3),repeat=len(ports)):
        if max(Counter(p).values())>2:continue
        labels.update(zip(ports,p))
        for R in product(range(4),repeat=len(real)):
            labels.update(zip(real,R))
            if any(labels[t]==3 and sum(s for v,s in zip(W,signs) if v==t) for t in real):continue
            for q in range(4):
                labels[0]=q
                seq=[(labels[v],s) for v,s in zip(W,signs)]
                word=traces(seq)
                if word is None:continue
                direct.add((p,q,word))
                if cv and q==3:continue
                if not cv and q==3 and D[0]>0:continue
                for f,g in product(range(3),repeat=2):
                    for h in (range(3) if cv else (q,)):
                        J=[f,g,*p]+([h,q] if cv else [])
                        if sorted(J)!=[0,0,1,1,2,2]:continue
                        if traces([(f,-1),(h,1),(g,-1)]+seq,True) is not None:
                            closed.add(tuple(sorted(sum(1<<j for j,c in enumerate(J) if c==i) for i in range(3))))
    assert direct==D[1]
    assert closed==close(D,cv)
if __name__=='__main__':
    check_merges()
    for n in range(1,5):
        for t,m in expressions(n):check(t,m==1)
        print('ternary nodes',n,len(expressions(n)),flush=True)
