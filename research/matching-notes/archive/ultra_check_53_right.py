"""Price relaxation on the five right terminals. Run with -B, assertions enabled."""
from ultra_check_51_routes import *
from ultra_check_51_faces import *
import ultra_check_51_price as lp
import sys
from functools import lru_cache
def accelerate():
    import ctypes
    fn=ctypes.CDLL
    try:
        ctypes.CDLL=lambda path:fn('./ultra_check_53_native.dylib')
        lp.accelerate()
    finally:
        ctypes.CDLL=fn
def program(k,W,strong=False):
    # Every non-base edge is a fresh occurrence, except Bx.
    q=4+k
    E=[(j,j+1) for j in range(0,2*q,2)]+[(1,2),(3,4),(0,5),(1,6),(0,6)]
    X=(1<<q)-1;F=X^7;Y=F|(7<<q)
    B={}
    for j in range(q+3):assert add(B,(2<<j)|int(j>=q))
    J=[];e=None
    for i,(path,l) in W:
        M=F^8
        for x in path:M^=1<<(x//2)
        M|=1<<(q+3+int(i==2))
        if i==1:e=len(E)
        for (u,v),P in zip([((2,4),(5,7)),((0,4),(3,7)),((2,7),(3,5))][i],(path[:l],path[l:])):
            for x in P+(v,):
                M|=1<<len(E);E.append((u,x));u=x^1
        assert add(B,M<<1|1)
        J.append((F|(1<<((i-1)%3))|(1<<(q+i)),M))
    old=lp.rows
    if e is not None and not strong:
        lp.rows=lambda E,q:(m for m in old(E,q) if not(m>>e&1 and m&8))
    try:
        z=lp.price(3,q,E,X,Y,J,B)
        if z:return E,J,z
    finally:lp.rows=old
def runs(k,first=False):
    for t in range(k+1):
        for perm in ([tuple(range(t))] if first else permutations(range(k),t)):
            for mask in range(1 if first else 1<<t):
                W=tuple((8+2*x)^((mask>>j)&1) for j,x in enumerate(perm))
                for l in range(t+1):yield W,l
def ids(T):
    return frozenset(x//2 for x in T[0])
def compact(G):
    n=Counter(x//2 for i,P in G for x in P[0])
    d={}
    H=[]
    for i,(W,l) in G:
        for x in W:
            if n[x//2]>=2 and x not in d:
                v=len(d)+8
                d[x]=v;d[x^1]=v^1
        H.append((i,(tuple(d[x] for x in W if x in d),sum(x in d for x in W[:l]))))
    return len(d)//2,tuple(H)
def links(i,P,j,Q,k):
    def make(i,T):
        W,l=T
        D=[-1]*(8+2*k)
        for (a,b),Z in zip([((2,4),(5,7)),((0,4),(3,7)),((2,7),(3,5))][i],(W[:l],W[l:])):
            for x in Z+(b,):D[x]=a;D[a]=x;a=x^1
        for x in range(8,len(D)):
            if D[x]<0:D[x]=x^1
        return D
    if (i,j)==(0,2):return True
    R,S=make(i,P),make(j,Q)
    return link(R,S,0)==(5 if i==0 else 2)
stats=Counter()
@lru_cache(None)
def check(k,W):
    (i,P),(j,Q)=W
    stats[k,i,j,'all']+=1
    if not links(i,P,j,Q,k):return False
    stats[k,i,j,'link']+=1
    # For pairs 0,2 there is no e. For 1,2 the actual Bx from 1 is usable.
    if not program(k,W,(i,j)==(1,2)):return False
    stats[k,i,j,'lp']+=1
    return True
def ok(i,P,j,Q):return check(*compact(((i,P),(j,Q))))
def scan(k,limit=0):
    tally=Counter()
    U=list(runs(k))
    for P in runs(k,True):
        Qs=[Q for Q in U if ok(0,P,1,Q)]
        Ts=[T for T in U if ok(0,P,2,T)]
        for Q in Qs:
            A=ids(P);B=ids(Q)
            if len(A|B)<k:continue
            for T in Ts:
                if not (A^B)<=ids(T): continue
                if not ok(1,Q,2,T):continue
                tally['triples']+=1
                W=tuple(enumerate((P,Q,T)))
                z=program(k,W)
                if z:
                    tally['feasible']+=1
                    if tally['feasible']<=3:print('Candidate',k,W,z,flush=True)
                    if limit and tally['feasible']>=limit:return tally
    return tally
if __name__=='__main__':
    if '--fast' in sys.argv:accelerate()
    for k in range(1+int(sys.argv[1])):
        print('k',k,scan(k,1),sorted(stats.items()),flush=True)

