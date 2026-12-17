"""Independent linear algebra, forced cancellation in the second augment, and lift tests."""
from itertools import product
from collections import Counter
from random import Random
import odd_joins as o

def basis(E,U):
    piv={}
    B=[]
    for j,(a,b) in enumerate(E):
        if U>>j&1:
            x,v=1<<j,(1<<a)^(1<<b)
            while v:
                h=v&-v
                if h not in piv:
                    piv[h]=(v,x)
                    break
                w,z=piv[h]
                x^=z
                v^=w
            if not v:B.append(x)
    return tuple(B)

def span(B):
    S={0}
    for y in B:
        S|={x^y for x in S}
    return S

def delta(M,x):
    return sum((1+j%2)*(-1 if x>>j&1 else 1) for j in range(M.bit_length()) if M>>j&1)

def classes(M,B):
    C=[tuple(x>>i&1 for x in B) for i in range(M.bit_length()) if M>>i&1]
    return all(any(c) for c in C) and len(C)==len(set(C))

def exhaustive():
    stats=Counter()
    R=Random(351)
    E=[(0,1),(1,0),(0,2),(2,1),(1,3),(3,0),(2,3),(3,3),(0,0)]
    for state in product(range(3),repeat=len(E)):
        U=sum((t>0)<<i for i,t in enumerate(state))
        M=sum((t==2)<<i for i,t in enumerate(state))
        if M==0:continue
        B=list(basis(E,U))
        if not classes(M,B):continue
        R.shuffle(B)
        for i in range(1,len(B)):
            if R.randrange(2):B[i]^=B[i-1]
        S=span(B)
        a,b=o.two_flips(M,E,B)
        assert a in S and b in S and a&b&M==M&-M
        BB,k=o.protecting_basis([M],E,B)
        assert len(BB)==len(B) and span(BB)==S
        H=span(BB[k:])
        assert a in H and b in H and len(H) in (2,4)
        stats['masks']+=1
        stats['pinned']+=int(U!=511)
        stats['equal']+=int(a==b)
        stats['outside_shared']+=int(bool(a&b&~M))
        stats['projection_even']+=int(M in S)
        x0=R.randrange(512)
        e=(M&-M).bit_length()-1
        for x in span(BB[:k]):
            x^=x0
            z=delta(M,x)-delta(M,x^a)-delta(M,x^b)+delta(M,x^a^b)
            assert z==4*(1+e%2)*(-1 if x>>e&1 else 1)
            good=sum(delta(M,x^u)%3!=0 for u in H)
            assert 4*good>=len(H)
            stats['cosets']+=1
            stats['sharp']+=int(4*good==len(H))
    print(stats)

def cancellation():
    # e=st, then s-u-v-t is the unique shortest path after deleting e.
    # The longer alternatives s-u-a-b-t, s-c-d-v-t require cancelling u-v.
    s,t,u,v,a,b,c,d=range(8)
    E=[(s,t),(s,u),(u,v),(v,t)]
    for i,j in ((u,a),(a,b),(b,t),(s,c),(c,d),(d,v)):
        E.extend([(i,j),(j,i)])
    M=(1<<len(E))-1
    assert min(sum((z>>i^z>>j)&1 for i,j in E) for z in range(1,255))==4
    assert M in span(basis(E,M))
    # Find an Euler circuit and split repeated vertices into distinct ports.
    stack=[(0,-1)]
    order=[]
    left=set(range(len(E)))
    while stack:
        x,j=stack[-1]
        h=next((i for i in sorted(left) if x in E[i]),None)
        if h is None:
            order.append(stack.pop())
        else:
            left.remove(h)
            y,z=E[h]
            stack.append((y^z^x,h))
    order.reverse()
    assert len(order)==17 and order[0][0]==order[-1][0]
    G=[None]*16
    seen={}
    for i,(x,j) in enumerate(order[:-1]):
        y,k=order[i+1]
        G[k]=(i,(i+1)%16) if E[k]==(x,y) else ((i+1)%16,i)
        if x in seen:G.append((seen[x],i))
        else:seen[x]=i
    assert len(G)==24
    B=basis(G,(1<<len(G))-1)
    S=span(B)
    assert M in S and classes(M,B)
    x,y=o.two_flips(M,G,B)
    assert x in S and y in S and x&y&M==1
    assert not ((x|y)&4)
    assert sorted([(x&M).bit_count(),(y&M).bit_count()])==[5,5]
    print('physical ring, connectors',G)
    print('projected',x&M,y&M,'lifts',x,y,'outer overlap',x&y&~M)

if __name__=='__main__':
    cancellation()
    exhaustive()
