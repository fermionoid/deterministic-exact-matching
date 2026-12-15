from ultra_check_46_hunt import G,pms,bits,cycle,functionals,tree
from itertools import product
def both(D,idx=(1,3,5),signs=(-1,-1)):
    i,j,h=idx
    g=G(D)
    A=[g.choice(k,{i:1,j:signs[0],h:2}[k]) if k in idx else g.choice(k) for k in range(len(D))]
    B=A[:];B[j]=g.choice(j,2*signs[1])
    return g,A,B
def mix(g,A,B,show=True):
 P=pms(g.d,g.f,g.E)
 def pieces(u):
  if not any(u):yield ();return
  j=next(i for i,t in enumerate(u) if t)
  for p in P:
    if (p>>j)&1 and all(u[q] for q in bits(p)):
        y=u[:]
        for q in bits(p):y[q]-=1
        for s in pieces(y):yield (p,)+s
 def get(U,V):
    return set(tuple(sorted(t)) for t in pieces([sum(x>>j&1 for x in U+V) for j in range(len(g.E))]))
 T0,T1,C=get(A,A),get(B,B),get(A,B)
 def xx(U):
    z=0
    for x in U:z^=x
    return z
 force=[(xx(A),1),(xx(B),1)]+[(t,0) for L in T0|T1 for t in L]
 Z=functionals(len(g.E),P,force)
 if Z and show:
    print('paths',g.E,A,B,len(P),len(T0),len(T1),len(C),'states',Z)
    def ids(K):return [list(bits(x)) for x in K]
    print('old', [ids(t) for t in T0],'new',[ids(t) for t in T1])
    for t in C: print('mix',ids(t),[(x&Z[0]).bit_count()%2 for x in t])
 return Z
if __name__=='__main__':
 D=[(0,2),(9,11),(1,5),(3,13),(6,10),(8,12),(4,7)]
 for s in product((1,-1),repeat=2):
    Z=mix(*both(D,(0,6,1),s))
