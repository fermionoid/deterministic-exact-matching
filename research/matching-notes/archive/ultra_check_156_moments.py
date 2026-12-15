"""Prouhet cancellation in the literal frozen reduction, arbitrary powers."""
import double_word as dw
from itertools import combinations,product
from collections import Counter
from math import comb
def parity(P):
    # sign of the list of DISTINCT indices
    a={j:i for i,j in enumerate(sorted(P))}
    seen=set()
    s=1
    for i in range(len(P)):
        if i not in seen:
            s=-s
            while i not in seen:
                seen.add(i);s=-s;i=a[P[i]]
    return s
def gen(k,copies):
    n=2**k
    E=[]
    for z in range(copies):
        a=[2*(j+z*n)+(j.bit_count()%2) for j in range(n)]
        b=[v^1 for v in a]
        P=[x for j in range(n//2) for x in (j,j+n//2)]
        E.extend((a[j],b[j],1) for j in range(n))
        E.extend((b[j],a[h],1) for j,h in zip(P,P[1:]+P[:1]))
    return E
def audit(k,copies):
    n=2**k;N=n*copies
    E=gen(k,copies)
    W=dw.build_word(2*N,E,N)
    P,t=W.permutation()
    assert all(v!=i and v!=i-1 for i,v in enumerate(P))
    total=Counter()
    for bits in product((0,1),repeat=copies):
        ids=tuple((2*z+v)*n+j for z,v in enumerate(bits) for j in range(n))
        D=W.lift(ids)
        I=[x for x,j in enumerate(W.word[::2]) if j in D]
        J=[P[x] for x in I]
        X=[x for x,j in enumerate(W.word[::2]) if j not in D]
        assert W.project_positions(X)==ids and dw.interleaves(P,X)
        sig=tuple((sum((j+1)**h for j in I),sum((j+1)**h for j in J)) for h in range(1,k+1))
        sign=parity([P[x] for x in X])
        total[sig,sign]+=1
    print('power,copies,N,m,d',k,copies,N,W.size,W.d,'distinct signatures',len(total),'multiplicities',list(total.values()))
    if N<=4:print(E,total)
    assert len(total)==2 and len({key[0] for key in total})==1 and set(total.values())=={2**(copies-1)}
def small(P,t):
    H=[]
    for X in combinations(range(1,len(P)+1),t):
        J=[P[i-1] for i in X]
        if all(x<=j<z for x,j,z in zip(X,sorted(J),X[1:]+(len(P)+1,))):
            H.append((X,J,parity(J),sum(X),sum(J),sum(i*i for i in X),sum(j*j for j in J)))
    assert len(H)==2 and H[0][2]==-H[1][2] and H[0][3:5]==H[1][3:5]
    if len(P)==8 and t==4:assert H[0][5:]==H[1][5:]
    print(P,t,H)
if __name__=='__main__':
    for P,t in [([4,2,3,1],2),([2,7,5,6,3,1,4],3),([4,5,8,6,2,7,1,3],4),([5,7,4,8,6,3,1,2],2)]:small(P,t)
    for k,b in [(1,1),(2,1),(3,1),(1,4),(2,2)]:audit(k,b)
