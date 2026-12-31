"""Independent physical examples for the exponential obstruction in review 186.
Run python3.11 -B ultra_check_186_family.py.  The proof covers arbitrary weights.
"""
from collections import Counter
from random import Random

# Cell choices are lists of (left index, internal right index).
O=[tuple(enumerate(q,1)) for q in ((1,2,3,4),(2,3,4,1),(2,4,3,1),(3,2,4,1))]
Y=[((1,1),(1,2),(2,3),(4,4)),((1,1),(1,3),(2,2),(4,4)),((1,2),(1,3),(2,4),(4,1))]
assert Counter(Y[0]+O[3])==Counter(Y[1]+O[1])
assert Counter(Y[1]+O[2])==Counter(Y[2]+O[0])

def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))

class Test:
    def __init__(self,h,W):
        self.h=h;self.s=s=6*h;self.L=L=6*s;self.N=N=3*(4*L+1)
        self.K=K=5*N
        self.T=(K-14*L,7*L,7*L)
        def right(x,t,c):
            inc=(0,2,1) if x%3==0 else (0,1,2)
            j=(t+inc[c])%5
            return 5*x+j if j else 5*((x+(0,2,1)[c])%N)
        self.Q=Q=[[right(r//5,r%5,c) for c in range(3)] for r in range(K)]
        rng=Random(620+W)
        self.w=[[rng.randint(-W,W) for c in range(3)] for r in range(K)]
        for c in range(3):
            d=(c+1)%3;inv={Q[r][d]:r for r in range(K)}
            assert len(inv)==K
            r=0
            for step in range(K):
                r=inv[Q[r][c]]
                if not r:assert step==K-1
        self.base=[0]*N
        self.groups={}
        for j,(c,sgn,k) in enumerate([(1,-1,1),(1,1,2),(2,1,2),(2,-1,1)]):
            a=[]
            for t in range(j*L,(j+1)*L):
                x=3*t+1;y=3*t
                if (c,sgn) in [(1,1),(2,-1)]:x,y=y,x
                self.base[x]=k
                a.append((x,y,k))
            self.groups[c,sgn]=a
        self.check([e for x,k in enumerate(self.base) for e in self.ordinary(x,k)],None,None)

    def internal(self,x,edges):
        return [(5*x+t,self.Q[5*x+t].index(5*x+j)) for t,j in edges]

    def ordinary(self,x,k):return [(5*x,0)]+self.internal(x,O[k])

    def metrics(self,edges):
        A=B=W=0
        for r,c in edges:
            A+=c==0;B+=c==1;W+=self.w[r][c]
        return A,B,W

    def check(self,M,o,i):
        K=self.K; Q=self.Q
        assert len(M)==K and len(set(M))==K
        deg=[0]*K
        assert len({Q[r][c] for r,c in M})==K
        for r,c in M:deg[r]+=1
        if o is not None:
            assert deg[o]==0 and deg[i]==2
            deg[o]+=1;deg[i]-=1
        assert min(deg)==max(deg)==1
        a,b,w=self.metrics(M)
        assert (a,b,K-a-b)==self.T
        return w

    def witness(self,o):
        p,t=divmod(o,5);N=self.N;s=self.s
        active={(p-q)%N for q in range(s)}
        candidates=[(p-q)%N for q in range(1,s,2) if (p-q)%3!=0][:self.h]
        assert len(candidates)==self.h
        S={(0,0,0):()}
        for j,x in enumerate(candidates):
            H=[self.metrics(self.internal(x,y)) for y in Y]
            found=next((plus(v,H[1]) for v in S
                        if all(minus(plus(v,H[1]),z) in S for z in H)),None)
            if found is not None:break
            S2={plus(v,self.metrics(self.internal(x,a))):seq+(k,) for v,seq in S.items() for k,a in enumerate(O)}
            assert 2*len(S2)>=3*len(S)
            S=S2
        else:raise ValueError("No small test collision, increase h")
        idx=5*x+1;seen=set();sums=[]
        for u,hval in enumerate(H):
            modes=self.base.copy()
            for y,k in zip(candidates[:j],S[minus(found,hval)]):modes[y]=k
            special={x:[(5*x,0),(5*x+3,2)]+self.internal(x,Y[u])}
            def rest(y,r):
                return self.internal(y,[(a,a+int(a<r)) for a in range(5) if a!=r])
            special[p]=rest(p,t)
            y=(x+1)%N
            while y!=p:
                r=3 if y%3==0 else 4
                special[y]=[(5*y+r,1)]+rest(y,r)
                y=(y+2)%N
            assert set(special)<=active
            def make():
                return [e for v,k in enumerate(modes) for e in (special[v] if v in special else self.ordinary(v,k))]
            a,b,_=self.metrics(make())
            for c,diff in [(1,self.T[1]-b),(2,self.T[2]-(self.K-a-b))]:
                pairs=self.groups[c,1 if diff>=0 else -1]
                for v,y,k in pairs:
                    if not diff:break
                    if v in active or y in active:continue
                    assert modes[v]==k and modes[y]==0
                    modes[v]=0;modes[y]=3-k;diff+=1 if diff<0 else -1
                assert diff==0
            M=make()
            sums.append(self.check(M,o,idx))
            seen.add(tuple(sorted(c for r,c in M if r==idx)))
        assert len(set(sums))==1 and len(seen)==3
        return o,idx,j,sums[0]
if __name__=="__main__":
    G=Test(16,3)
    print("K, T",G.K,G.T)
    for o in [0,1,4,7,12,1383,G.K-1]:
        print("o,i,zero-based candidate,label",G.witness(o))

