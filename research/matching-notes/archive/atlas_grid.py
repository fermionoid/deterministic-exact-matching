"""Which alternating intervals between the two true optima are locally optimal?"""
from exchange_atlas import *

def grid(A):
    if len(A.true[0])<2:return
    (c,X),(d,Y)=sorted(A.true[0].values())
    u=(X^Y)&X
    first=A.E[(u&-u).bit_length()-1][0]
    v=first
    XX=[];YY=[]
    while True:
        x=A.inc[v]&X

        a,b,w=A.E[x.bit_length()-1]
        v^=a^b
        y=A.inc[v]&Y
        a,b,w=A.E[y.bit_length()-1]
        v^=a^b
        XX.append(x)
        YY.append(y)
        if v==first:break
    k=len(XX)
    assert k*2==bits(X^Y)
    res=[]
    for i in range(k):
        P=X
        U=0
        line=[]
        for off in range(k):
            j=(i+off)%k
            P^=XX[j]
            U^=A.supp[XX[j].bit_length()-1]
            assert bits(U)==2
            p=A.p(P)
            if A.true[U][p][1]!=P:line.append(-1)
            else:line.append(int((U,p) in A.init))
            P^=YY[j]
            U^=A.supp[YY[j].bit_length()-1]
        assert line[0]==1 and line[-1]>=0
        res.append(line)
    return res,XX,YY

def reach(g,back=False,seed=True):
    k=len(g)
    good={(i,t) for i,row in enumerate(g) for t,v in enumerate(row) if t==0 or seed and v==1}
    q=list(good)
    for i,t in q:
        for j,w in [(i,t+1),(i-1,t+1)]+([(i,t-1),(i+1,t-1)] if back else []):
            j%=k
            if 0<=w<k and (j,w) not in good and g[j][w]>=0:
                q.append((j,w))
                good.add((j,w))
    return any((i,k-1) in good for i in range(k))

def show(A):
    g,XX,YY=grid(A)
    for i,row in enumerate(g):
        print(''.join('ox!'[v] for v in row),XX[i].bit_length()-1,YY[i].bit_length()-1)
    print([reach(g,back,seed) for back,seed in product2()])

def product2():return [(a,b) for a in (False,True) for b in (False,True)]

def survey(m,count,tries,seed):
    from projective_atlas import project,allcovers,build
    rng=Random(seed)
    stats=Counter()
    for j in range(count):
        n,E=project(m,rng)
        allM=allcovers(n,E)
        for k in range(tries):
            z=build(m,n,E,allM,rng)
            if not z:continue
            A=Atlas(*z)
            g=grid(A)[0]
            t=tuple(reach(g,a,b) for a,b in product2())
            stats[t]+=1
            if not t[-1] and stats[t]<4:
                show(A)
                print('grid miss',z,flush=True)
                A.close(local=0,ideal=True,root_only=True)
                print('all slides',not A.missed(0),flush=True)
            break
        if not j%200:print(m,j,stats,flush=True)
    print('end',m,stats,flush=True)

if __name__=='__main__':
    import sys
    show(Atlas(*hard()))
    if sys.argv[1:]:survey(*map(int,sys.argv[1:]))


def random_cases(n,ct,seed=299,prob=.45):
    rng=Random(seed+n)
    stats=Counter()
    for _ in range(ct):
        E=[(i,j,rng.randint(-1000,1000)) for i,j in combinations(range(n),2) if (i%2==0 and j==i+1) or rng.random()<prob]
        sig=rng.getrandbits(len(E))
        A=Atlas(n,E,sig)
        if len(A.true[0])<2:continue
        g=grid(A)[0]
        valid=tuple(reach(g,a,b) for a,b in product2())
        root=any(min(row)>=0 for row in g)
        col=any(min(g[(j-t)%len(g)][t] for t in range(len(g)))>=0 for j in range(len(g)))
        key=root,col,*valid
        stats[key]+=1
        if not valid[0] and stats[key]==1:
            show(A)
            print("sample missed",n,E,sig,flush=True)
    print(n,stats,flush=True)



def splits(g,seed=False,combine=0):
    n=len(g)
    good=[[False]*n for i in range(n)]
    for length in range(1,n+1):
        t=length-1
        for i in range(n):
            if g[i][t]<0:continue
            good[i][t]=t==0 or seed and g[i][t]==1 or any(
                good[i][a-1] and good[(i+a)%n][t-a] for a in range(1,length))
            if combine and not good[i][t]:
                good[i][t]=any(good[i][x-1] and good[(i+y)%n][t-y] for x in range(1,length)
                     for y in range(1,x))
    return any(a[-1] for a in good),good

