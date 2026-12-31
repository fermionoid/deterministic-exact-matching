"""Small-instance reference using all blue subsets for each one-hole table.
Exponential search here is only a test oracle, not an implementation of the runtime bound."""
from itertools import combinations, product, permutations
from collections import defaultdict, Counter
from random import Random

def bits(s):
    while s:
        b=s & -s
        yield b.bit_length()-1
        s-=b

def subsets(s):
    q=s
    while True:
        yield q
        if not q:return
        q=(q-1)&s

def par(seq):
    return (-1)**sum(a>b for i,a in enumerate(seq) for b in seq[i+1:])

def random_tree(N,rng):
    roots=list(range(N))
    while len(roots)>1:
        a=roots.pop(rng.randrange(len(roots)))
        b=roots.pop(rng.randrange(len(roots)))
        roots.append((a,b))
    return roots[0]

def code(D,x):
    return sum(((x>>j)&1)<<i for i,j in enumerate(bits(D)))

class Regions:
    def __init__(self,n,blue,tree):
        self.n=n
        self.blue=tuple(blue)
        self.N=N=n+len(blue)
        self.leaf=[1<<j for j in range(n)]+[(1<<i)|(1<<j) for i,j in blue]
        self.children={}
        self.below={}
        self.L={}
        self.V={}
        self.anc={}
        self.q={}
        def init(t):
            if type(t)==int:
                a=t
                self.L[a]=1<<a
                self.V[a]=self.leaf[a]
                self.below[a]={a}
            else:
                b,c=map(init,t)
                a=N+len(self.children)
                self.children[a]=(b,c)
                self.L[a]=self.L[b]|self.L[c]
                self.V[a]=self.V[b]|self.V[c]
                self.below[a]={a}|self.below[b]|self.below[c]
            return a
        self.root=init(tree)
        assert self.L[self.root]==(1<<N)-1
        def locate(a,path):
            self.anc[a]=path+(a,)
            for b in self.children.get(a,()):locate(b,path+(a,))
        locate(self.root,())
        self.D={}
        self.U={}
        for a in self.V:
            outside=0
            for i,v in enumerate(self.leaf):
                if not (self.L[a]>>i)&1:outside|=v
            D=self.V[a]&outside
            self.D[a]=D
            self.U[a]={code(D,s):(self.V[a]^D)|s for s in subsets(D)}
        self.w=max(d.bit_count() for d in self.D.values())
        self.height=max(len(x)-1 for x in self.anc.values())
        self.table={}
        self.rev=defaultdict(list)
        self.nontie=0
        self.boxes=0
        for a in sorted(self.V):self.build(a)
        self.cost=[0]*N
        for a,(b,c) in self.children.items():
            for v,scale in ((b,1<<self.D[c].bit_count()),(c,1)):
                for j,p in enumerate(bits(self.D[v])):
                    for i in bits(self.L[v]):
                        if self.leaf[i]>>p&1:self.cost[i]+=scale*(1<<j)*self.q[a]
    def merge(self,a,left,right):
        b,c=self.children[a]
        if left not in self.U[b] or right not in self.U[c]:return None
        x=self.U[b][left]
        y=self.U[c][right]
        z=code(self.D[a],x|y)
        if x&y or self.U[a][z]!=(x|y):return None
        sign=(-1)**sum((y&((1<<i)-1)).bit_count() for i in bits(x))
        slope=(left<<self.D[c].bit_count())|right
        return z,sign,slope
    def eval(self,a,selected,hole=None,lo=0):
        if a==hole:return lo,1,0,0
        if a not in self.children:
            cover=self.leaf[a] if selected>>a&1 else 0
            top=code(self.D[a],cover)
            if self.U[a][top]!=cover:return None
            return top,1,0,0
        b,c=self.children[a]
        B=self.eval(b,selected,hole,lo)
        C=self.eval(c,selected,hole,lo)
        if B is None or C is None:return None
        T=self.merge(a,B[0],C[0])
        if T is None:return None
        z,sig,d=T
        return z,sig*B[1]*C[1],B[2]+C[2]+self.q.get(a,0)*d,d
    def build(self,a):
        records=defaultdict(list)
        for hole in [None,*sorted(self.below[a])]:
            mask=(self.L[a]^(self.L[hole] if hole is not None else 0))>>self.n
            for lo in self.U[hole] if hole is not None else [0]:
                for subset in subsets(mask):
                    ans=self.eval(a,subset<<self.n,hole,lo)
                    if ans is None:continue
                    top,sign,score,slope=ans
                    records[hole,lo,top].append((score,slope,subset,sign))
        forbid=set()
        for key,opts in records.items():
            best={}
            for score,d,_,_ in opts:best[d]=max(best.get(d,0),score)
            for (e,v),(f,u) in combinations(best.items(),2):
                if (v-u)%(f-e)==0:forbid.add((v-u)//(f-e))
        qa=0
        while qa in forbid:qa+=1
        if a in self.children:self.q[a]=qa
        for (hole,lo,top),opts in records.items():
            self.boxes+=1
            values=[s+qa*d for s,d,_,_ in opts]
            assert values.count(max(values))==1
            self.nontie+=int(len(opts)>1)
            j=values.index(max(values))
            _,d,S,sign=opts[j]
            self.table[a,hole,top,lo]=(S,sign,values[j])
            self.rev[a,hole,lo].append((top,S,sign))
    def complete(self,ordered):
        endpoints=[u for edge in ordered for u in edge]
        assert len(set(endpoints))==len(endpoints)
        marks=sum(1<<v for v in endpoints)
        ans={}
        for S in range(1<<len(self.blue)):
            selected=marks|(S<<self.n)
            # Test the original matching condition with no tree states.
            word=endpoints+[u for i in bits(S) for u in self.blue[i]]
            yes=sorted(word)==list(range(self.n))
            z=self.eval(self.root,selected)
            assert yes==(z is not None)
            if yes:
                score=sum(self.cost[i] for i in bits(selected))
                assert z[2]==score
                leaforder=sorted(bits(selected),key=lambda i:self.path(i))
                word2=[u for j in leaforder for u in bits(self.leaf[j])]
                assert z[1]==par(word2)
                ans[S]=(score,par(word))
        return ans
    def path(self,i):
        seq=self.anc[i]
        return tuple(int(self.children[a][1]==b) for a,b in zip(seq,seq[1:]))

def test():
    rng=Random(7901)
    hits=Counter()
    for z in range(120):
        n=rng.choice((4,6,8))
        blue=rng.sample(list(combinations(range(n),2)),rng.randrange(min(8,n)+1))
        tree=random_tree(n+len(blue),rng)
        R=Regions(n,blue,tree)
        hits['tables']+=R.boxes
        hits['multi']+=R.nontie
        hits['max q']=max(hits['max q'],max(R.q.values()))
        for r in (0,1,2):
            for S in combinations(range(n),2*r):
                hits['full']+=len(R.complete(tuple(zip(S[::2],S[1::2]))))
    print(dict(hits))
if __name__=='__main__':
    test()
