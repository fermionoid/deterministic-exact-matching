"""Two-arm stress instance. Integer unit z=1/(2n). One charged and one opposite arm."""
from fractions import Fraction as Fr

def explicit(n):
    assert n%4==0
    r,t=-2,-1
    slots={};flowers={}
    arm=[];N=[];runs=[]
    def edge(u,v):return tuple(sorted((u,v)))
    for k in range(2):
        v=lambda i:6*n*k+2*i-2
        u=lambda i:v(i)+1
        for j in range(1,n+1):
            a=(2*j if j<=n//2 else n+2*j)-1
            group=(u(a),v(a+1),v(n+j))
            flowers[k,j]=group
            for x in group:
                assert x not in slots
                slots[x]=(k,j)
        base=[edge(v(i),u(i)) for i in range(1,3*n+1)]
        act=[edge(r,v(1))]+[edge(u(i),v(i+1)) for i in range(1,3*n)]+[edge(u(3*n),t)]
        arm.append((base,act))
        N+=base
    def fee(e):
        i,j=e
        # plus arm (k=0): count the plus odd cuts crossed.
        # minus arm (k=1): length 2 on the unique inner connector.
        b=[slots[v] for v in e if v in slots]
        if len(b)==2 and b[0]==b[1]:return 2*b[0][0]
        return sum(k==0 for k,s in b)
    A=arm[0][1]+arm[1][0];C=arm[0][0]+arm[1][1]
    for e in N+arm[0][1]+arm[1][1]:
        vals=[slots[x] for x in e if x in slots]
        crossed=[f for f in vals if vals.count(f)==1]
        ls=[fee(e)-sum(i==0 for i,j in crossed),
            len(vals)-fee(e)-sum(i==1 for i,j in crossed)]
        assert min(ls)>=0 and (e not in N or ls==[0,0])
    curr=sum(map(fee,A))-fee(arm[0][1][0])
    assert curr<=n and sum(map(fee,N))==3*n and sum(map(fee,C))==5*n
    for old,new in zip(arm[0][1][1:],arm[0][0]):
        assert curr<3*n
        curr+=fee(new)-fee(old)
    assert curr==3*n
    V=set(range(12*n))|{r,t}
    def inside(e,S):return set(e)<=S
    def cross(e,S):return len(set(e)&S)==1
    def budget(S):
        return sum(x in slots for x in S)-sum(len(set(G)&S)%2 for G in flowers.values())
    assert budget(V)==4*n
    first=None
    for stage in [0,1]:
        exempt=set()
        for (k,j),G in flowers.items():
            if stage==1:
                assert set(G)&first=={G[2]}
                exempt.add(G[2])
            else:exempt.add(G[int(j>n//2)])
        score={e:sum(i in slots and i not in exempt for i in e) for e in N}
        assert sum(score.values())==4*n and all(sum(score[e] for e in N if e not in W)==2*n for W in (A,C))
        Y={r:2*n,t:2*n} # twice local value in units z
        for base,act in arm:
            c=0
            for v,u in base:
                Y[v]=2*(c-n);c+=score[(v,u)]
                Y[u]=2*(n-c)
            assert c==2*n
        mass={r:0,t:0}
        for e in N:
            for i in e:mass[i]=score[e]
        y={v:Y[v]+mass[v] for v in V}
        for e in set(N+A+C):
            assert sum(y[x] for x in e)==(0 if e in N else sum(mass[x] for x in e))
        # Threshold n/2+1/2 in units z. No equalities.
        S={v for v in V if abs(Y[v])<n+1}
        E=sum((Y[v]<-n-1)-(Y[v]>n+1) for v in V)
        assert E==2
        if stage==0:first=S
        def stats(T):
            Q=[e for e in N if inside(e,T)]
            Z={v for e in Q for v in e}
            return sum(score[e] for e in Q),budget(Z),budget(T)
        out=(stats(S),stats(V-S))
        ranks=(sum(cross(e,S) for e in W) for W in [A,C,N])
        assert list(ranks)==[2,2,4]
        if stage==0:
            assert out==((2*n,0,0),(2*n-4,4*n-8,4*n)),out
        else:
            assert out[0][:2]==(2*n,2*n) and out[1][:2]==(2*n-4,2*n-8),out
        runs.append(out)
    return runs

def actual():
    D=2
    eps=Fr(1,10**20*D**4)
    z=eps/2
    n=1/(2*z)
    assert n.denominator==1 and n%4==0
    assert n==16*10**20
    t=(n/2+Fr(1,2))*z
    assert Fr(1,4)<t<Fr(1,3)
    assert 4*n*z==D and 2*n*z==1
    assert (2*n-8)*z>Fr(1,10**5)
    print('large instance: n',n,'z',z,'threshold',t)
if __name__=='__main__':
    for n in (4,8,40,400):
        print('integer units, n',n,explicit(n))
    actual()

