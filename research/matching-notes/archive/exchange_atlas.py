"""Small-instance laboratory for parity reservoirs at two omitted vertices."""
from itertools import combinations
from functools import lru_cache
from random import Random
from collections import Counter

def members(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def bits(z):return bin(z).count('1')

class Atlas:
    def __init__(self,n,E,sig,k=1):
        self.n=n
        self.k=k
        self.E=E
        self.sig=sig
        self.V=(1<<n)-1
        self.inc=[0]*n
        self.supp=[]
        for i,(a,b,w) in enumerate(E):
            self.inc[a]|=1<<i;self.inc[b]|=1<<i
            self.supp.append((1<<a)|(1<<b))
        self.U=[sum(1<<a for a in s) for j in range(k+1) for s in combinations(range(n),2*j)]
        # independent exhaustive oracles for the cheapest and both real parities.
        @lru_cache(None)
        def best(W):
            if not W:return {0:(0,0)}
            v=(W&-W).bit_length()-1
            z={}
            for i in members(self.inc[v]):
                a=self.supp[i]
                if (a&W)!=a:continue
                for p,(t,P) in best(W^a).items():
                    p^=(sig>>i)&1
                    b=(t+E[i][2],P|(1<<i))
                    if p not in z or z[p]>b:z[p]=b
            return z
        self.true={s:best(self.V^s) for s in self.U}
        self.init={}
        for s,Q in self.true.items():
            if Q:
                c,P=min(Q.values())
                self.init[s,self.p(P)]=c,P
        self.cur=dict(self.init)
        self.used=set()
        self.prev={}
        best.cache_clear()

    def p(self,P):return bits(P&self.sig)&1
    def w(self,P):return sum(self.E[i][2] for i in members(P))
    def cost(self,P):return self.w(P),P

    def paths(self,P,Q):
        R=P^Q
        while R:
            seed=R&-R
            grow=seed
            z=0
            while grow:
                b=grow&-grow
                grow^=b
                if z&b:continue
                z|=b
                i=b.bit_length()-1
                a,y,w=self.E[i]
                grow|=(self.inc[a]|self.inc[y])&R&~z
            R^=z
            W=0
            for i in members(z):W^=self.supp[i]
            yield W,z

    def close(self,limit=100,local=None,front=True,allparts=False,debug=False,root_only=False,slide=True,ideal=False):
        cnt=Counter()
        def insert(U,P,c,parent):
            k=U,self.p(P)
            if ideal and self.true[U].get(k[1])!=(c,P):return
            if k in self.cur and self.cur[k]<=(c,P):return
            self.cur[k]=c,P
            self.prev[P]=parent
            cnt[parent[0]]+=1
        prev={}
        for it in range(limit):
            old=self.cur.copy()
            changed=[(a,b) for a,b in old.items() if prev.get(a)!=b]
            if not changed:break
            for (U,p),(c,P) in changed:
                # erase selected edges and add admissible external edges
                if bits(U)<2*self.k:
                    for i in members(P):
                        insert(U|self.supp[i],P^(1<<i),c-self.E[i][2],('erase',i,P))
                for a in members(U):
                    for i in members(self.inc[a]):
                        x,y,t=self.E[i]
                        if x==a and U>>y&1:
                            insert(U^self.supp[i],P|(1<<i),c+t,('fill',i,P))
                        if slide and not (U>>(x^y^a)&1):
                            j=(P&self.inc[x^y^a]).bit_length()-1
                            insert(U^self.supp[i]^self.supp[j],P^(1<<i)^(1<<j),c+t-self.E[j][2],('slide',i,P))
                if local==0:continue
                for (W,q),(d,Q) in old.items():
                    if P==Q:continue
                    if local is not None and bits(U^W)>2*local:continue
                    if (old[W,q]!=prev.get((W,q))) and Q<P:continue
                    paths=list(self.paths(P,Q))
                    if len(paths)<=1:continue
                    if allparts:
                        by=[(0,0)]
                        for v,b in paths:by.extend([(x^v,y^b) for x,y in by])
                        paths=by[1:-1]
                    for v,b in paths:
                        for T,R,S in ((U,P,Q),(W,Q,P)):
                            A=T^v
                            if bits(A)>2*self.k:continue
                            B=R^b
                            insert(A,B,self.w(B),('mix',b,R,S))
            if debug:
                print('round',it,len(changed),len(self.cur),dict(cnt),self.missed(0),flush=True)
            if root_only and not self.missed(0):break
            prev=old
        return cnt

    def missed(self,U):
        return [v for p,v in self.true[U].items() if self.cur.get((U,p))!=v]
    def check(self):
        for (U,p),(c,P) in self.cur.items():
            M=U
            for i in members(P):
                assert not (M&self.supp[i])
                M|=self.supp[i]
            assert M==self.V
            assert self.cost(P)==(c,P) and self.p(P)==p
            assert self.true[U][p]<=(c,P)
        return Counter(bits(U) for U in self.U if self.missed(U))

    def trace(self,P):
        if P in self.used:return
        self.used.add(P)
        if P in self.prev:
            op=self.prev[P]
            for Q in op[2:]:self.trace(Q)
            print(P,self.cost(P)[0],op)
        else:
            print(P,self.cost(P)[0],"seed",next(k for k,b in self.init.items() if b[1]==P))

def hard():
    E=[(2*i,2*i+1,0) for i in range(10)]+[
    (6,5,10),(4,3,-7),(2,1,-6),(0,7,2),(12,11,11),
    (10,0,-16),(1,9,-12),(8,13,16),(14,9,-18),(8,17,3),
    (16,3,11),(2,15,3),(10,15,4),(14,4,-20),(5,19,7),
    (18,11,8),(13,17,19),(16,7,-3),(6,19,17),(18,12,-34)]
    return 20,E,sum(1<<i for i in (0,21,23,26))

if __name__=="__main__":
    for loc in [1,2]:
        A=Atlas(*hard())
        print('start',len(A.init),A.check(),A.true[0])
        A.close(debug=True,local=loc)
        print('end',A.check())
        if (0,1) in A.cur:A.trace(A.cur[0,1][1])
