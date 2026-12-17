"""Construct even folded layers of two arcs, and a shortest odd winding.

The public step_pair and shortest functions use the initial cyclic labels, 0,...,n-1.
The planar routine even_chain uses the folded labels, 1,...,m. It works with an
undecorated permutation since deleting any shared consecutive pair is confluent.
"""
from math import gcd
def norm(x,n):
    r=x%n
    return min(r,n-r)
def step_pair(n,s):
    if n<3 or n%2!=1 or gcd(n,s)!=1:raise ValueError("odd length >= 3 and a unit step needed")
    return [norm(s*i,n) for i in range(1,n//2+1)]
def even_chain(B):
    B=list(B)
    if sorted(B)!=list(range(1,len(B)+1)):raise ValueError("permutation needed")
    A=sorted(B)
    while len(A)>1:
        J={a:i for i,a in enumerate(A)}
        e=next(((u,v) for u,v in zip(B,B[1:]) if abs(J[u]-J[v])==1),None)
        if e is None:raise ValueError("pair need not come from plane arcs")
        for p in e:A.remove(p);B.remove(p)
        yield e
def even(n,s,d):
    B=step_pair(n,s)
    if d<0 or d>n//2 or d%2:raise ValueError("feasible even d needed")
    C=set()
    for i,(x,y) in enumerate(even_chain(B)):
        if 2*i>=d:break
        C.update((x,y,n-x,n-y))
    return C
def winding(n,s):
    step_pair(n,s)
    out=[]
    for b in range(1,n,2):
        h=(-s*b)%n
        a=h if h%2 else h-n
        if abs(a)>=b:
            out.append((abs(a),b,1 if a>0 else -1,s%n))
        else:
            out.append((b,abs(a),s%n,1 if a>0 else -1))
    return min(out)
def shortest(n,s):
    q,p,u,v=winding(n,s)
    if 2*q>=n:return None
    C=set()
    for i in range(q):
        # Select t_i congruent to i mod two and closest to ip/q.
        t=i+2*((i*(p-q)+q)//(2*q))
        j=(i*u+t*v-u*(n//2+1))%n
        C.update((j,(j+u)%n))
    assert len(C)==2*q
    # Reflection i -> -i fixes the spoke 0.
    assert all((-x)%n in C for x in C)
    return C
