"""Exact checks for ultra_review_225.md. Python 3.10+, assertions enabled."""
from itertools import combinations, product
from random import Random
from collections import Counter

def matchings(seq):
    if not seq:
        yield ()
        return
    x,*rest=seq
    for y in rest:
        for M in matchings([z for z in rest if z!=y]):
            yield ((x,y),)+M

def bit(S,v):
    return (S>>v)&1

def cross(S,e):
    return bit(S,e[0])^bit(S,e[1])

def k(S,W):
    return sum(cross(S,e) for e in W)

def parity(S,T):
    return (S&T).bit_count()&1

def check_identity():
    odds=[i for i in range(64) if i.bit_count()%2]
    counts=Counter()
    for W in matchings(range(6)):
        for S in odds:
            if k(S,W)!=1:
                continue
            (u,v),=[e for e in W if cross(S,e)]
            a,b=(u,v) if bit(S,u) else (v,u)
            for T in odds:
                f,g=bit(T,a),bit(T,b)
                r=parity(S,T)
                m=sum(cross(T,(i,j)) for i,j in W if bit(S,i) and bit(S,j))
                error=2*(r-m)-(2*r-1)*(f+g)-abs(f-g)
                assert error==2*((f==g)*(m%2)-m)
                assert -2*m<=error<=0
                if k(T,W)==1:assert error==0
                counts[error]+=1
    print("ordered identities",sum(counts.values()),sorted(counts.items()))

# Evaluate the target directly. Do not use the residual identity here.
def evaluate(A,W,Z,p):
    n=len(p)
    def edge(e):
        i,j=e
        return p[i]+p[j]+sum(z*cross(S,e) for S,z in Z)
    assert all(k(S,A)==1 for S,_ in Z)
    ea=sum(abs(edge(e)) for e in A)
    gw=sum(abs(edge(e)) for e in W)
    dw=sum(abs(z)*(k(S,W)-1) for S,z in Z)
    Q=[sum(p[i] for i in range(n) if bit(S,i))
       +sum(w*parity(S,T) for T,w in Z) for S,z in Z]
    F=[]
    h=0
    for v in range(n):
        occ=[i for i,(S,z) in enumerate(Z) if bit(S,v)]
        h=max(h,sum(abs(Z[i][1]) for i in occ))
        linear=sum(Z[i][1]*Q[i] for i in occ)
        quadratic=sum((2*parity(Z[i][0],Z[j][0])-1)*Z[i][1]*Z[j][1]
                      for i in occ for j in occ)
        F.append(p[v]**2+2*linear-quadratic)
    P=max(map(abs,p))
    assert max(map(abs,Q))<=P+h+ea
    lhs=sum(abs(F[u]-F[v]) for u,v in W)
    rhs=(2*P+2*h)*gw+(6*(P+h+ea)+3*h)*dw
    assert lhs<=rhs<=9*(P+h+ea)*(gw+dw)
    return lhs,gw,dw,ea,h,P

def test():
    rng=Random(225)
    A=((0,1),(2,3),(4,5))
    sets=[s for s in range(1,64) if s.bit_count()%2 and k(s,A)==1]
    scale=10**20
    counts=Counter()
    for W in matchings(range(6)):
        for S,T in combinations(sets,2):
            for a,b in product((1,-1),repeat=2):
                for mode in (0,1):
                    unit=scale if mode==0 else 1
                    Z=[(S,a*unit),(T,b*unit)]
                    p=[0]*6
                    for i,j in W:
                        p[i]=scale*rng.randint(-2,2)
                        p[j]=-p[i]-sum(z*cross(s,(i,j)) for s,z in Z)
                    if mode==1:
                        p[W[0][0]]+=1
                    lhs,g,d,*_=evaluate(A,W,Z,p)
                    counts['graphs']+=1
                    if g+d==0: counts['zero']+=1
                    if 0<g+d<=5: counts['tiny']+=1
    print('two signed sets',dict(counts))
    for turn in range(1200):
        n=2*rng.randint(2,8)
        A=tuple((i,i+1) for i in range(0,n,2))
        s=rng.sample(range(n),n)
        W=tuple(zip(s[::2],s[1::2]))
        Z=[]
        for _ in range(rng.randint(1,16)):
            i=rng.randrange(len(A))
            S=1<<rng.choice(A[i])
            for j,(x,y) in enumerate(A):
                if j!=i and rng.getrandbits(1): S|=1<<x|1<<y
            Z.append((S,rng.choice([-scale,-1,1,scale])))
        if turn%4==0: Z.append((Z[0][0],-Z[0][1]))
        p=[rng.randint(-scale,scale) for _ in range(n)]
        evaluate(A,W,Z,p)
    print('many indexed sets',1200)
    for t in (3,11,101):
        S=(1<<t)-1
        W=tuple((i,i+t)for i in range(t))
        A=((0,t),)+tuple((i,i+1) for i in range(1,t,2))+tuple((i+t,i+1+t) for i in range(1,t,2))
        lhs,g,d,ea,h,P=evaluate(A,W,[(S,1)],[t*t]*t+[-t*t-1]*t)
        assert (lhs,g,d,ea,h,P)==(2*t*(t-1)*t*t,0,t-1,(t-1)*(2*t*t+1),1,t*t+1)
    print('necessity of EA: t=3,11,101')

if __name__=="__main__":
    check_identity()
    test()
