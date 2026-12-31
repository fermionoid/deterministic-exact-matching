"""Exploratory only. A returned solution is to be checked with exact integers."""
from itertools import combinations,product
from collections import Counter
from fractions import Fraction
from pathlib import Path
from functools import lru_cache
import ctypes as c
from ultra_check_46_tree import exc,tree
def bits(x):
    while x:
        yield (x&-x).bit_length()-1
        x&=x-1
def rank(rows):
    ps={}
    for x in rows:
        while x:
            u=x.bit_length()-1
            if u not in ps:
                ps[u]=x;break
            x^=ps[u]
    return ps

def functionals(d,P,constraints):
    # columns of all PM rows and all constraint vectors span the observable space.
    keep=sorted(rank(list(P)+[u for u,v in constraints]))
    R={}
    for u,v in constraints:
        while u:
            i=u.bit_length()-1
            if i not in R:R[i]=(u,v);break
            x,y=R[i];u^=x;v^=y
        if not u and v:return []
    out=[]
    for b in range(1<<(len(keep)-len(R))):
        x=0
        for i in keep:
            if i in R:
                z,v=R[i]
                bit=((z&x).bit_count()^v)&1
            else:
                bit=b&1;b>>=1
            x|=bit<<i
        assert all((u&x).bit_count()%2==v for u,v in constraints)
        out.append(x)
    return out

def pms(d,f,E):
    n=d+2*f
    A=[[] for i in range(n)]
    for j,(a,b) in enumerate(E):
        A[a].append((b,1<<j));A[b].append((a,1<<j))
    for a,b in [(i,(i+1)%d) for i in range(d)]+[(d+2*i,d+2*i+1) for i in range(f)]:
        A[a].append((b,0));A[b].append((a,0))
    @lru_cache(None)
    def rec(U):
        if not U:return (0,)
        x=next(bits(U))
        return tuple(t|j for y,j in A[x] if U>>y&1 for t in rec(U^(1<<x|1<<y)))
    return sorted(set(rec((1<<n)-1)))
def cycle(k):
    return [(0,k)]+[(i,2*k-i) for i in range(1,k)]

class G:
    def __init__(self,D):
        self.D=D;self.d=2*len(D)
        self.E=[];self.f=0
    def path(self,e,seq=()):
        a,b=e;z=0
        def edge(x,y):
            t=tuple(sorted((x,y)))
            if getattr(self,'fresh',False):
                self.E.append(t)
                return 1<<(len(self.E)-1)
            if t not in self.E:self.E.append(t)
            return 1<<self.E.index(t)
        for i in seq:
            self.f=max(self.f,abs(i))
            y=self.d+2*(abs(i)-1)+(i<0)
            z+=edge(a,y);a=y^1
        z+=edge(a,b)
        return z
    def choice(self,i,*seq):return self.path(self.D[i],seq)
    def run(self,base,repairs,stats):
        lib=c.CDLL(str(Path(__file__).with_name("ultra_check_46_lp.dylib").resolve())).search
        # The labelled cheapest representatives need only be witnesses.
        # Every required L needs one such assignment, actual minima only help.
        W=[base];constraints=[]
        def xor(A):
            x=0
            for a in A:x^=a
            return x
        constraints.append((xor(base),1))
        for (i,j),B in repairs:
            constraints.append((base[i]^base[j]^xor(B),0))
            W.append([a for t,a in enumerate(base) if t not in (i,j)]+list(B))
        P=pms(self.d,self.f,self.E);d=len(self.E)
        Q=functionals(d,P,constraints)
        assert d<64
        stats['cases']+=1;stats['labels']+=len(Q)
        if not Q:return
        Z=[sum(x>>j&1 for x in A) for A in W for j in range(d)]
        x=(c.c_double*d)()
        ans=c.c_int()
        rc=lib(d,len(P),(c.c_uint64*len(P))(*P),len(W),(c.c_int*len(Z))(*Z),len(Q),(c.c_uint64*len(Q))(*Q),c.byref(ans),x)
        if rc<0:stats['uncertain']-=rc
        if rc>0:
            q=Q[ans.value]
            print('candidate',self.D,exc(self.D),self.f,self.E,'base',base,'repairs',repairs,'q',q,'weight',list(x),'nPM',len(P),stats,flush=True)
            raise SystemExit
def trial():
    s=Counter()
    for k in (6,7,8):
        for i in range(1,k-4):
            for a,b in product((1,-1),repeat=2):
                G0=G(cycle(k))
                A=[G0.path(e) if t not in (i,i+2,i+4) else G0.choice(t,{i:1,i+2:a,i+4:2}[t]) for t,e in enumerate(G0.D)]
                G0.run(A,[((i,i+2),[A[i],G0.choice(i+2,2*b)])],s)
        print('k',k,s,flush=True)
if __name__=='__main__':trial()
