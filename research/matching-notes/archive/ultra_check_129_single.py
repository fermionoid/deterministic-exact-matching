"""Exercise exactly the two frozen functions, supplying an independent Ring API.
Other mainline modules are neither loaded nor scanned.
"""
import ast
from collections import defaultdict,Counter
from pathlib import Path
from itertools import combinations
from random import Random

f=Path(__file__).with_name('ring_single.py')
parts=[a for a in ast.parse(f.read_text()).body if isinstance(a,ast.FunctionDef) and a.name in ('parent','unordered')]
api={}
exec(compile(ast.Module(body=parts,type_ignores=[]),str(f),'exec'),api)
parent=api['parent'];unordered=api['unordered']

def E(x,y):return (x,y) if x<y else (y,x)
def side(x):return (x+x//2)%2
def allcases(d):
    C=[(x,y) for x,y in combinations(range(2*d),2) if side(x)==side(y) and y-x not in (1,2*d-1)]
    if d<=4:
        for k in range(len(C)+1):yield from combinations(C,k)
    else:
        rng=Random(129+d)
        yield []
        if d<=6:yield C
        yield [e for e in C if 0 in e]
        for _ in range(6):yield rng.sample(C,min(len(C),d//2+2))
class G:
    def __init__(self,d,C):
        self.D=d;self.chords=frozenset(C)
        n=2*d
        self.h=[(a+(1 if a%2 else -1))%n for a in range(n)]
        self.inc=[{x^1,self.h[x]} for x in range(n)]
        for x,y in C:self.inc[x].add(y);self.inc[y].add(x)
    def enumerate(self):
        def gen(V,holes):
            if not V:
                if not holes:yield frozenset()
                return
            x=min(V);A=V-{x}
            if holes:yield from gen(A,holes-1)
            for y in self.inc[x]&A:
                for m in gen(A-{y},holes):
                    yield m|{E(x,y)}
        return gen(set(range(2*self.D)),2)
    def state(self,M):
        return tuple(sorted(set(range(2*self.D))-{x for e in M for x in e}))
    def forward(self,X):
        M,x,y=X;P={}
        for i,j in M:P[i]=j;P[j]=i
        a=self.h[x];b=P[a]
        if b!=a^1:return M-{E(a,b)}|{E(x,a)},b,y
        if y==x^1:return M-{E(a,b)}|{E(x,y)},b,a
        j=y^1;w=P[j]
        return M-{E(a,b),E(j,w)}|{E(x,a),E(j,y)},b,w
    def anchor(self,i):return (self.roots[i],*self.state(self.roots[i]))
    def predecessors(self,X):return self.rev[X]
    def check(self):
        self.rev=defaultdict(list);T=list(self.enumerate())
        by=defaultdict(list);stats=Counter()
        for M in T:
            k=1+sum(j!=(i^1) for i,j in M)
            if k%2==0:continue
            by[k+1].append(M)
            u,v=self.state(M)
            for X in ((M,u,v),(M,v,u)):
                self.rev[self.forward(X)].append(X)
        for r in range(2,self.D+1,2):
            T=set(by[r])
            self.roots=[M for M in by[r] if not M&self.chords]
            assert len(self.roots)==self.D
            q={M:len(M&self.chords) for M in T};potential={};par={}
            for M in T:
                a=par[M]=parent(self,M)
                if M in self.roots:
                    assert a is None
                    potential[M]=0;continue
                u,v=self.state(M);R=[]
                for x,y in ((u,v),(v,u)):
                    t=(M,x,y);first=self.forward(t)[0]
                    for i in range(1,self.D+1):
                        t=self.forward(t)
                        if q[t[0]]<q[M]:break
                    assert q[t[0]]==q[M]-1
                    R.append((i,x,first))
                assert a==min(R)[2]
                stats['ties']+=R[0][0]==R[1][0]
                stats['tie_distinct']+=R[0][0]==R[1][0] and R[0][2]!=R[1][2]
                potential[M]=(q[M]-1)*self.D+min(R)[0]
            assert all(par[M] is None or potential[par[M]]<potential[M] for M in T)
            got=list(unordered(self))
            assert len(got)==len(T) and set(got)==T
            stats.update(tests=1,states=len(T),nonroots=len(T)-self.D)
        return stats

if __name__=='__main__':
    res=Counter()
    for d in range(2,15,2):
        for C in allcases(d):res.update(G(d,C).check())
        print("through",d,res,flush=True)

