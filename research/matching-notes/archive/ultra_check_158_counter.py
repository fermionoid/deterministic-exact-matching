"""Round 158. Test both obstructions explicitly on the produced permutations."""
import one_orbit as oo
from itertools import combinations,permutations,product
from collections import Counter

def valid(P,X):
    X=sorted(X)
    return all(x<=y<z for x,y,z in zip(X,sorted(P[i]for i in X),X[1:]+[len(P)]))
def sign(Y):
    a={j:i for i,j in enumerate(sorted(Y))}
    s=1;seen=set()
    for i in range(len(Y)):
        if i not in seen:
            s=-s
            while i not in seen:
                seen.add(i);s=-s;i=a[Y[i]]
    return s
def orbit(P):
    i=0;seen=set()
    while i not in seen:
        seen.add(i)
        i=P[i]
    assert not i and len(seen)==len(P) and P[0]==len(P)-1
    assert all(v not in (i,i-1) for i,v in enumerate(P))
def evaluate(W,P,D):
    X=[i for i,a in enumerate(W.word[::2]) if a not in D]
    assert valid(P,X)
    V=[P[i] for i in X]
    return X,sum(V)-sum(X),sign(V)
def switched(b):
    E=[(4*j+x,4*j+y,1)for j in range(b) for x,y in [(0,2),(1,3),(0,3),(1,2)]]
    W=oo.build_orbit(4*b,E,2*b)
    P,t=W.permutation();orbit(P)
    const=Counter()
    for bits in product(range(2),repeat=b):
        ids=tuple(4*j+2*v+i for j,v in enumerate(bits)for i in range(2))
        D=W.lift(ids)
        X,ell,s=evaluate(W,P,D)
        assert ell==W.d-2*b and W.project_positions(X)==ids
        const[s*(-1)**sum(bits)]+=1
    assert len(const)==1
    print('signed output',b,len(P),W.d,ell,'counts',2**(b-1),'per sign')
def gap():
    E=[(i,3+j,int(i!=j))for i in range(3) for j in range(3)]
    W=oo.build_orbit(6,E,1);I=W.core.instance
    P,t=W.permutation();orbit(P)
    delta=Counter()
    Q=Counter()
    for S in permutations(range(3)):
        ids=[3*i+j for i,j in enumerate(S)]
        r=sum(E[u][2]for u in ids)
        D=set()
        for u in ids:
            for a in I.ports[u]:
                D.update(range(a,(a//(2*I.q+1)+1)*(2*I.q+1)))
        X,ell,s=evaluate(W,P,D)
        assert len(X)-t==2*(1-r)
        assert ell==len(D)-3
        Q[r,len(X)-t]+=1
        coeff=1 if r in (0,3) else -1
        for i in X:delta[i]+=coeff
    assert all(not d for d in delta.values()) and len(Q)==3
    print('gap output',len(P),W.d,t,'(red,k-t) counts',Q)
def small():
    for m in range(6,17,2):
        P=[m-1]+list(range(2,m-1))+[0,1]
        orbit(P);t=m//2+1
        assert all(not valid(P,X) for X in combinations(range(m),t))
        for X in [[i]for i in range(m-2)]+[[1,3],[0,m-2],[0,m-1]]:assert valid(P,X)
    P=[5,2,0,4,1,3];orbit(P)
    W=[]
    for X in combinations(range(6),2):
        if valid(P,X):
            V=[P[i] for i in X]
            W.append((X,sum(V)-sum(X),sign(V)))
    print('small',W)
    best=min(v for x,v,s in W)
    assert sum(s for x,v,s in W if best==v)==0
if __name__=='__main__':
    small()
    for b in [1,2,3]:switched(b)
    gap()
