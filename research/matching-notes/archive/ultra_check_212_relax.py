"""Independent third-rotation counterexamples for interval_weight, no mainline imports."""
from itertools import combinations

def edge(x,y):
    return (min(x,y),max(x,y))

def basics(p):
    n=len(p)
    assert len(set(p))==n and n%2
    assert all(j!=i and p[p[j]]==i for i,j in enumerate(p))
    assert all((p[i]-p[i-1])%n not in (1,n-1) for i in range(n))

def image(p,X):
    n=len(p)
    b=[0]*n
    for i in X:
        b[p[i]]+=1;b[p[(i+1)%n]]+=1
    s=b[0]+sum(b[1::2])-sum(b[2::2])
    assert s%2==0
    y=[s//2]
    for t in b[1:]:
        y.append(t-y[-1])
    assert b[0]==y[0]+y[-1]
    return y

def make():
    # Name an old point (sheet,0,label); new points (sheet,1,E) or (sheet,2,O).
    paths=[[(0,1),(2,3),(4,5),(6,)],[(i,) for i in range(7)],[(2,0,3),(4,1,5),(6,)]]
    L=160;H=14*L
    order=[];number=0
    for a,pack in enumerate(paths):
        start=number*L
        number+=len(pack)
        for j in range(1,H+1):
            order.append((a,1,(start+j-1)%H))
            order.append((a,2,(start+j+3*a)%H))
            if j==H:
                order.extend((a,0,v) for v in pack[0])
            elif not j%L and j//L<len(pack):
                order.extend((a,0,v) for v in pack[j//L])
    index={v:i for i,v in enumerate(order)}
    p=tuple(index[(a+1)%3,b,i] for a,b,i in order)
    return order,p

def core():
    O,p=make()
    n=len(p)
    basics(p)
    assert n==13461
    adj=[[[] for _ in range(n)] for _ in range(2)]
    U={};V={}
    for col,P in enumerate((range(n),p)):
        for i,v in enumerate(P):
            w=P[(i+1)%n]
            adj[col][v].append(w);adj[col][w].append(v)
            a,b,t=O[v];z,q,u=O[w]
            if a==b==z==q==0:
                (V if col else U)[edge(t,u)]=i
    assert set(U)=={(0,1),(2,3),(4,5)}
    assert set(V)=={(0,2),(0,3),(1,4),(1,5)}
    # Any violating closed alternating walk can be rotated to start off the core.
    for i,(a,b,t) in enumerate(O):
        if a==b==0:continue
        for color in (0,1):
            F={i}
            for length in range(1,9):
                g=adj[color^((length-1)%2)]
                F={w for u in F for w in g[u]}
                assert length%2 or i not in F
    assert len(U)<4
    X=tuple(sorted(V.values()))
    Y={i:t for i,t in enumerate(image(p,X)) if t}
    assert Y=={U[0,1]:2,U[2,3]:1,U[4,5]:1}
    print("NO-core D,d,X,Y",n,len(X),X,Y)

if __name__=='__main__':
    p=(1,3,6,0,2,7,4,8,5)
    basics(p)
    X=(0,1,3,4)
    y=image(p,X)
    assert min(y)==0 and max(y)==2
    print('weak example:',X,y,'binary answers in same layer',
          sum(set(image(p,s))<={0,1} for s in combinations(range(9),4)))
    core()
