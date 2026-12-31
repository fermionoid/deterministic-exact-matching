"""Odd cyclic orders with a prescribed first nonzero H_s.
Only standard Python. Symbols U_i,V_i are auxiliary labels.
"""
from itertools import permutations,product
from collections import Counter,deque
from math import comb,factorial

def family(m,L=None):
    assert m>=3
    a=m//2
    q=2*m*(m-1)
    if L is None:L=(a+1)*q
    assert L>2*a+1
    def chain(col):
        M=[]
        for i in range(L):
            M.extend([('V' if col else 'U',i),('U' if col else 'V',(i-a)%L)])
        out=[]
        h=0
        for x,y in zip(M,M[1:]+M[:1]):
            out.append(x)
            i,j=(x[1],y[1]) if x[0]==('V' if col else 'U') else (y[1],x[1])
            if j>i:
                if h==m:
                    out.append(('F',0,0))
                else:
                    for t in range(m):
                        out.append(('P',t,h) if col else ('P',h,t))
                        if t<m-1:out.append(('T',h,t))
                h+=1
        assert h==2*a+1
        return out
    A=chain(False);B=chain(True)
    assert len(A)==len(set(A))==2*L+m*(2*m-1)+int(m%2==0)
    assert len(B)==len(A) and set(A)==set(B)
    ind={x:i for i,x in enumerate(A)}
    return A,tuple(ind[x] for x in B),len(A)-q

def odd(p,D):
    u=sorted(p)
    return all((j-i)%2 for i,j in zip(u,u[1:]+[u[0]+D]))
def sign(w):
    return -1 if sum(x>y for i,x in enumerate(w) for y in w[i+1:])%2 else 1

def distance(A,B):
    # Undirected alternating walks from core to core, no internal core vertex.
    # This does not use the orientation or the lag construction in the proof.
    D=len(A)
    core={i for i,x in enumerate(A) if len(x)==3}
    N=[[[] for _ in range(D)] for c in range(2)]
    for c,O in enumerate((tuple(range(D)),B)):
        for i,j in zip(O,O[1:]+O[:1]):
            N[c][i].append(j);N[c][j].append(i)
    todo=deque();done=set()
    for v in core:
        for c in (0,1):
            for u in N[c][v]:
                if u not in core:todo.append((u,1-c,1));done.add((u,1-c))
    shortest=None
    while todo:
        u,c,d=todo.popleft()
        for v in N[c][u]:
            if v in core:
                if shortest is None:shortest=d+1
            elif (v,1-c) not in done:
                todo.append((v,1-c,d+1));done.add((v,1-c))
    # Independently rule out a directed cycle of alternating states on auxiliary labels.
    left={(u,c) for u in range(D) if u not in core for c in (0,1)}
    while left:
        sinks={s for s in left if all((v,1-s[1]) not in left for v in N[s[1]][s[0]])}
        if not sinks:return shortest,False
        left-=sinks
    return shortest,True

def data(m,L=None):
    A,B,k=family(m,L)
    D=len(A);pos={x:i for i,x in enumerate(B)}
    ind={x:i for i,x in enumerate(A)}
    fixed={i for i,x in enumerate(A) if x[0] in ('U','V','F')}
    rows=[ind['P',i,0] for i in range(m)]
    terms=[]
    for p in permutations(range(m)):
        opt=tuple(ind['P',i,p[i]] for i in range(m))
        assert opt==tuple(rows[i]+2*p[i] for i in range(m))
        S=fixed|set(opt)
        assert len(S)==k and odd(S,D) and odd([pos[i] for i in S],D)
        eps=sign([pos[i] for i in sorted(S)])
        terms.append((opt,eps))
        assert eps==terms[0][1]*sign(p)
    return A,B,k,terms

def coeffs(terms,s):
    # Exact expansion after dividing out the shared product over auxiliary labels.
    # All coefficients are arbitrary precision integers.
    out=Counter()
    m=len(terms[0][0])
    for a in product(range(s+1),repeat=m):
        b=1
        for t in a:b*=comb(s,t)
        for opt,eps in terms:
            out[sum(a),sum(t*i for t,i in zip(a,opt))]+=eps*b
    return {x:v for x,v in out.items() if v}
if __name__=='__main__':
    import sys
    if "--small" in sys.argv:
        for L in (19,24):
            A,B,k=family(3,L)
            print(len(A),k,*B)
        sys.exit()
    for m,L in ((3,19),(3,None),(4,None),(5,None)):
        A,B,k,terms=data(m,L)
        assert len(terms)==factorial(m)
        d,ac=distance(A,B)
        assert ac and (L==19 or d>len(A)-k)
        print("m,D,k,shortest,solutions",m,len(A),k,d,len(terms),"(needs exhaustiveness check)" if L==19 else "(separated)")
        if m==3:print("B",*B);print("options",terms)
        for s in range(1,m):
            c=coeffs(terms,s)
            print("s",s,"nonzero coefficients",len(c),"first",min(c.items()) if c else None)
            assert bool(c)==(s==m-1)


