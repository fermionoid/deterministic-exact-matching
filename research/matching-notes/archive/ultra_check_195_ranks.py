"""Independent checks of the three finite-horizon reductions (no third-party code)."""
from random import Random
from collections import Counter

rng = Random(195)


def pairings(nodes):
    if not nodes:
        yield ()
        return
    u, *rest = nodes
    for t, v in enumerate(rest):
        for q in pairings(rest[:t]+rest[t+1:]):
            yield ((u,v),)+q


def tour(M,N):
    seen = {0}
    for _ in range(2*len(M)):
        for a,b in M+N:
            if a in seen or b in seen:
                seen.update((a,b))
    return len(seen)==2*len(M)


def counts(K,E):
    nbr = [[] for i in range(2*K)]
    for j,(a,b) in enumerate(E):
        nbr[a].append((b,int(j>=K)))
        nbr[b].append((a,int(j>=K)))
    out = [0]*(K+1)
    def visit(S,r):
        if not S:
            out[r]+=1
            return
        i = (S&-S).bit_length()-1
        for j,c in nbr[i]:
            if S>>j&1:
                visit(S^(1<<i)^(1<<j),r+c)
    visit((1<<(2*K))-1,0)
    return out


def aes(x,y):
    z=0
    while y:
        if y&1:
            z^=x
        x<<=1
        if x&256:
            x^=0x11b
        y>>=1
    return z


class Field:
    def __init__(self,p):
        self.p=p
        self.mul = [[aes(a,b) if p==256 else a*b%p for b in range(p)] for a in range(p)]
        self.add = [[a^b if p==256 else (a+b)%p for b in range(p)] for a in range(p)]
        self.neg = [a if p==256 else -a%p for a in range(p)]
        self.inv=[0]+[self.mul[a].index(1) for a in range(1,p)]
    def ranks(self,A,B,T):
        n=len(A)
        assert n==T*len(B)
        pivots={}
        arc=[(i,j,c) for i,row in enumerate(A) for j,c in enumerate(row) if c]
        ranks=[]
        for step in range(T+1):
            following=[]
            for col in B:
                y=[0]*n
                for i,j,c in arc:
                    y[i]=self.add[y[i]][self.mul[c][col[j]]]
                following.append(y)
                x=col[:]
                for j in range(n):
                    if not x[j]:
                        continue
                    if j not in pivots:
                        scale=self.mul[self.inv[x[j]]]
                        pivots[j]=[scale[z] for z in x]
                        break
                    scale=self.mul[self.neg[x[j]]]
                    for h in range(j,n):
                        x[h]=self.add[x[h]][scale[pivots[j][h]]]
            B=following
            ranks.append(len(pivots))
        return ranks


def build(field,kind,K,E,r,choice):
    bip=kind=="bip"
    mod=kind=="rank1"
    d=K if bip else 2*K
    k=2*r if mod else r
    T=(2*K if mod else K)+1
    q=2 if bip or mod else 3
    n=q*T
    A=[[0]*n for _ in range(n)]
    B=[[0]*n for _ in range(q)]
    def factor():
        return rng.randrange(1,field.p) if choice=="general" else 1
    if bip:
        for j,(a,b) in enumerate(E[K:]):
            if a%2:
                a,b=b,a
            assert a%2==0 and b%2==1 and not A[b//2][a//2]
            A[b//2][a//2]=0 if j>=K and choice=="F" else factor()
        B[0][K-1]=factor()
    else:
        # D and F are normalized for enumeration, then permute all physical
        # vertices before defining signs, and vary the two roots.
        order=list(range(2*K))
        if choice=="general":
            rng.shuffle(order)
        Dinv=[None]*d
        for a,b in E[:K]:
            i,j=sorted((order[a],order[b]))
            Dinv[i]=(j,field.neg[1])
            Dinv[j]=(i,1)
        R=[[0]*d for _ in range(d)]
        for j,(a,b) in enumerate(E[K:]):
            x,y=sorted((order[a],order[b]))
            val=0 if j>=K and choice=="F" else factor()
            R[x][y],R[y][x]=val,field.neg[val]
        for i,(j,c) in enumerate(Dinv):
            A[i][:d]=[field.mul[c][a] for a in R[j]]
        u,v=(order[0],order[1]) if choice!="general" else tuple(order[x] for x in rng.choice(E[:K]))
        if choice=="general" and rng.randrange(2):
            u,v=v,u
        if mod:
            assert not A[u][v]
            A[u][v]=field.neg[Dinv[u][1]]
            B[0][v]=1
        else:
            B[0][u]=B[2][v]=B[2][n-1]=1
            assert n-1==d+T+1
    for j in range(T):
        A[d+j+1][d+j]=factor()
    B[0][d+k+1]=factor()
    B[1][d]=factor()
    return field.ranks(A,B,T),n


def check():
    fields={p:Field(p) for p in [251,256]}
    stats=Counter()
    examples=Counter()
    for K in range(2,6):
        D=tuple((i,i+1) for i in range(0,2*K,2))
        F=tuple((i,(i+1)%(2*K)) for i in range(1,2*K,2))
        for G in pairings(range(2*K)):
            if not tour(F,G) or not tour(D,G):
                continue
            E=D+F+G
            C=counts(K,E)
            examples[K]+=1
            variants=[("three",251),("three",256),("rank1",256)]
            if all((u^v)&1 for u,v in E):
                variants.append(("bip",251))
            for r in range(1,K):
                for kind,p in variants:
                    stats[kind,p,bool(C[r])]+=1
                    field=fields[p]
                    baseline,n=build(field,kind,K,E,r,"F")
                    assert baseline[-2:]==[n-1,n]
                    for _ in range(12):
                        ranks,n=build(field,kind,K,E,r,"general")
                        if not C[r]:
                            assert ranks[-2] < n
                            break
                        if ranks[-2] == n:
                            break
                    else:
                        raise AssertionError((E,r,p,kind))
            if K==4 and G==((0,2),(1,4),(3,6),(5,7)):
                print("all-ones example",C,build(fields[256],"rank1",K,E,3,"ones"))
    print("graphs",sorted(examples.items()))
    print("trials",sorted(stats.items()))
    # The invalid characteristic-zero two-input use at K=2.
    E=((0,1),(2,3),(1,2),(3,0),(0,2),(1,3))
    assert counts(2,E)==[1,0,2]
    ranks,n=build(fields[251],"rank1",2,E,1,"F")
    print("wrong characteristic, F only",ranks,n)
    assert ranks[-2]==n


if __name__=="__main__":
    check()

