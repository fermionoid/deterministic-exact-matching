"""Keep track of the two paths in each row at Petersen vertices."""
from ultra_check_52_bags import *
def subtype(T,E,M,F,i):
    # Split edge occurrences of M_i+F according to their A and B components.
    I=[E[j] for j in range(len(E)) if M>>j&1]
    P=I+[j for j in range(5) if F>>j&1]
    A=T[::2];B=T[1::2]
    x,y=A[(i+1)%3],A[(i+2)%3]
    o=(1<<x)^(1<<y)
    L=set()
    h=(1<<len(I))-1
    full=(1<<len(P))-1
    for v in masks(tuple(P)).get(o,()):
        if conn(support(P,v))[x]!=conn(support(P,v))[y]:continue
        d=conn(support(P,full^v))
        if d[B[i]]!=d[B[(i+2)%3]]:continue
        L.add((support(P,v^(full^h)),support(P,v^h)))
    return L
def good(T,V,t):
    A=T[::2];B=T[1::2]
    for i in range(3):
        for j in range(3):
            if i==j:continue
            same=t[i]==t[j]
            if (j-i)%3!=(2 if same else 1):continue
            k=3-i-j
            c=conn(V[i][0]|V[j][1])
            if same:
                if c[A[k]]!=c[B[(i+1)%3]] or c[A[j]]!=c[B[(k+1)%3]]:return False
            else:
                if c[A[k]]!=c[B[(k+1)%3]] or c[A[j]]!=c[B[(i+1)%3]]:return False
    return True
def passes(T,E,M,F):
    W=[subtype(T,E,M[i],F,i) for i in range(3)]
    return {bits for bits in product([0,1],repeat=2) if any(good(T,V,(0,)+bits) for V in product(*W))}
if __name__=='__main__':
    h=Counter()
    for T,sp in places():
        shape=tuple(sorted(Counter(T).values(),reverse=True))
        for U in mult(sp):
            for E,M,R,F,_ in config(T,sp,U):
                w=passes(T,E,M,F)
                if not w:continue
                h[shape,sum(U[:5]),(0,0) in w]+=1
    print(h)
