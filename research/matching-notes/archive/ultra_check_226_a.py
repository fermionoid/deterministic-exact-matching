"""Integer stress tests for the anchored and clipped inequality. Python >=3.10."""
from itertools import combinations,product
from random import Random
from collections import Counter

def pm(v):
    if not v:
        yield ()
        return
    a,*rest=v
    for b in rest:
        for M in pm([t for t in rest if t!=b]):
            yield ((a,b),)+M

def parity(S,T):
    return 2*(len(S&T)%2)-1

def test(A,W,Z,p,T,cap=None,weak=False):
    n=len(p);I=range(len(Z))
    S,z=zip(*Z)
    def crossings(J,s):
        return [x if x in s else y for x,y in J if (x in s) != (y in s)]
    orig=[crossings(A,s) for s in S]
    assert all(len(a)==1 for a in orig)
    a=[b[0] for b in orig]
    B=[s-{v} for s,v in zip(S,a)]
    k=[crossings(W,s) for s in S]
    assert all(len(x)%2==1 for x in k)
    sig=[[parity(s,t) for t in S] for s in S]
    def G(J):
        return sum(abs(p[u]+p[v]+sum(z[i]*(int((u in S[i])!=(v in S[i]))
                                                -int(a[i] in (u,v))) for i in I))
                   for u,v in J)
    ga,gw=G(A),G(W)
    D=sum(abs(z[i])*(len(k[i])-1) for i in I)
    err=ga+gw+D
    def load(b):
        return max(sum(abs(z[i]) for i in I if v in b[i]) for v in range(n))
    h=load(B)
    assert h>0
    C=T+20*(h+err) if cap is None else cap
    q=[p[a[i]]+sum(z[j]*sig[i][j] for j in I if a[i] in B[j]) for i in I]
    qc=[min(C,max(-C,x)) for x in q]
    def values(p,b):
        out=[]
        for v in range(n):
            at=[i for i in I if v in b[i]]
            out.append(p[v]**2+2*sum(z[i]*qc[i] for i in at)
                       -sum(sig[i][j]*z[i]*z[j] for i in at for j in at))
        return out
    F=values(p,B)
    good=[(u,v) for u,v in W if max(abs(p[u]),abs(p[v]))<=T]
    val=sum(abs(F[u]-F[v]) for u,v in good)
    if weak:return val,err
    assert C>=T+20*(h+err)
    assert val<=9*C*err
    # Separate diagnostics for the change of the anchor. Direct target
    # above uses only quantities in the question.
    b=[loc[0] if len(loc)==1 else a[i] for i,loc in enumerate(k)]
    H=[s-{v} for s,v in zip(S,b)]
    assert load(H)<=2*h
    x=[p[v]-sum(z[i] for i in I if a[i]==v) for v in range(n)]
    p1=[x[v]+sum(z[i] for i in I if b[i]==v) for v in range(n)]
    F1=values(p1,H)
    L=0
    for i in I:
        y=x[b[i]]+sum(sig[i][j]*z[j] for j in I if b[i] in S[j])
        assert abs(q[i]-y)<=err
        L+=abs(z[i]*(q[i]-y))
        if abs(p[b[i]])<=T or abs(p[a[i]])<=T:assert q[i]==qc[i]
    assert L<=3*h*err
    assert sum(abs(F[v]-F1[v]) for v in range(n) if abs(p[v])<=T)<=8*h*err
    return err,val,len(good),sum(i!=j for i,j in zip(q,qc)),h,load(S)

def count(ret,scale):
    err,val,good,clip,h,H=ret
    stats['tests']+=1
    stats['with good edge']+=bool(good)
    stats['zero with good edge']+=bool(not err and good)
    stats['tiny with good edge']+=bool(0<err<=10 and good and scale>=10**12)
    stats['clipped with good edge']+=bool(clip and good)

stats=Counter()
A=((0,1),(2,3),(4,5))
s=[frozenset(x) for size in [3,5] for x in combinations(range(6),size)
   if sum((u in x)!=(v in x) for u,v in A)==1]
rng=Random(226)
for W in pm(range(6)):
    for S,U in combinations(s,2):
        for i,j in product((-1,1),repeat=2):
            Z=[(S,i),(U,j)]
            p=[]
            for v in range(3):
                z=rng.randrange(-4,5);p.extend((z,-z))
            count(test(A,W,Z,p,2),1)

# Arbitrarily many different sets having a common anchor. One interior
# pair moves to the anchor; two weak pairs can also be exchanged.
L=10**15
for m in (4,17,101):
    A=tuple((2*i,2*i+1) for i in range(m+1))
    Z=[(frozenset([0,2*i,2*i+1]),(1 if i in (2,3) else L)) for i in range(1,m+1)]
    p=[0,0,L,-L]+[0]*(2*m-2)
    for t in (0,1):
        W=((0,2),(1,3))+(((4,6),(5,7))+A[4:] if t else A[2:])
        ret=test(A,W,Z,p,L)
        count(ret,L)
        print('anchor',m,'(error, lhs, eligible, clipped, h, full load)',ret)

# Huge unobserved anchors; large clipping and small errors coexist.
for rnd in range(800):
    n=2*rng.randrange(4,10)
    A=tuple((i,i+1) for i in range(0,n,2))
    W=((0,2),(1,3))+A[2:]
    p=[0,0,0,0]
    for _ in range(2,len(A)):
        t=rng.choice([0,1,-1,L*10000000])
        p.extend((t,-t))
    Z=[]
    for _ in range(rng.randint(1,16)):
        row=rng.randrange(2,len(A))
        sign=rng.choice((-1,1))
        base={rng.choice(A[row]),0,1,2,3}
        for j,e in enumerate(A[2:],2):
            if j!=row and rng.randrange(2):base.update(e)
        Z.append((frozenset(base),L*sign))
    if rnd%2==0:Z.append((frozenset((0,2,3)),1))
    if rnd%3==0:Z.append((frozenset((0,1,4)),1))
    if rnd%5==0:p[1]+=1
    count(test(A,W,Z,p,2),L)
print(stats)

# A smaller cap C=T fails for a zero-error six-vertex instance.
for k in (3,10,1000000):
    A=((0,1),(2,3),(4,5));W=((1,2),(3,4),(5,0))
    Z=[(frozenset((1,2,3)),1),(frozenset((1,2,3,4,5)),k-1)]
    p=[-k,k,0,0,-1,1]
    assert test(A,W,Z,p,1)[0:2]==(0,0)
    for C in (1,k-1,k):
        assert test(A,W,Z,p,1,C,True)==(2*(k-C),0)
print('small-cap obstruction verified')
