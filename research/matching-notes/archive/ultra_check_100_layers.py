"""Two nontrivial zero-cost SCCs and two roots. Check rational identities by
clearing the common denominator of all shifted states. No scalar evaluation."""
import ultra_check_100_cyclic as P
from itertools import product
from collections import Counter
E=[(0,1,0),(1,0,0),(2,3,0),(3,2,0),
   (0,2,1),(1,3,0),(1,3,1),(2,4,0),(3,5,1),(2,5,2)]
P.NE=len(E)
X=[{16**j:1} for j in range(P.NE)]
def sub(x,y):
    return P.plus(x,P.scale(y,-1))
A=sub(P.one,P.times(X[0],X[1]))
B=sub(P.one,P.times(X[2],X[3]))
den=P.times(A,B)
k=2
h=6
states=[(u,j) for u in range(6) for j in range(k+1)]
roots={(u,j) for u,j in states if u>=4}
parents={x:[] for x in states}
for j in range(k+1):
    for i,(u,v,c) in enumerate(E):
        if j+c<=k:parents[u,j].append(((v,j+c),i))
Q={(v,j):[den if i==2*j+v-4 else {} for i in range(h)] for v,j in roots}
def mul(val,x):
    return [P.times(val,u) for u in x]
def add(*vs):
    return [P.plus(*u) for u in zip(*vs)]
for j in range(k+1):
    # Solve each two-state SCC by hand, leaving one global denominator A B.
    f=[P.times(A,X[7]) if i==2*j else P.times(A,X[9]) if i==2*(j+2)+1
       else {} for i in range(h)]
    g=[P.times(A,X[8]) if i==2*(j+1)+1 else {} for i in range(h)]
    Q[2,j]=add(f,mul(X[2],g));Q[3,j]=add(g,mul(X[3],f))
for j in range(k+1):
    def exit(v,l,arc):
        if l>k:return [{} for i in range(h)]
        # Recreate the internal 2,3 solutions with denominator B only.
        v2=[X[7] if i==2*l else X[9] if i==2*(l+2)+1 else {} for i in range(h)]
        v3=[X[8] if i==2*(l+1)+1 else {} for i in range(h)]
        val=add(v2,mul(X[2],v3)) if v==2 else add(v3,mul(X[3],v2))
        return mul(X[arc],val)
    f=exit(2,j+1,4)
    g=add(exit(3,j,5),exit(3,j+1,6))
    Q[0,j]=add(f,mul(X[0],g));Q[1,j]=add(g,mul(X[1],f))
checks=0
for state in states:
    if state in roots:continue
    assert Q[state]==add(*(mul(X[e],Q[w]) for w,e in parents[state]))
    for w,e in parents[state]:
        # derivative(q_v) = q_w / local_den, including external arcs
        local=A if state[0]<2 else B
        for a,b in zip(Q[state],Q[w]):
            lhs=sub(P.times(P.deriv(a,e),den),P.times(a,P.deriv(den,e)))
            assert P.times(lhs,local)==P.times(b,den)
            checks+=1
stats=Counter()
for s in states:
    for x in range(h):
        for y in range(x):
            a,b=Q[s][x],Q[s][y]
            if not (a and b):continue
            # Variable-dependent linear forms killing the chosen state.
            Y={u for u in states if sub(P.times(Q[u][x],b),P.times(Q[u][y],a))}
            exceptional={u for u in states if u not in Y and
                         any(v in Y for v,e in parents[u])}
            T=Y&roots
            while True:
                new=T|{u for u in states if u not in exceptional and
                       any(v in T for v,e in parents[u])}
                if new==T:break
                T=new
            assert T==Y
            stats["profiles"]+=1
            if exceptional:stats["nontrivial"]+=1
            stats["peak exceptions"]=max(stats["peak exceptions"],len(exceptional))
print("states, scalar derivative checks",len(states),checks,stats)

