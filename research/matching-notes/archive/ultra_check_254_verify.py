"""Check physical_trap on small pieces and a legal (k,c,p,s)=(4,4,0,0) instance.
Indices in the core are 1-based letters, physical positions zero-based.
Gigantic examples are checked with repeated cores and gaps stored once.
"""
from itertools import combinations,product
from collections import Counter

class Params:
    def __init__(self,a,b):
        self.a=a
        self.b=b
        self.mod=b**a-1
        self.C=4*a+4
        self.W=self.C*(self.mod-1)
        self.h=a*(b-1)-1
        self.d=self.W*self.h
        self.D=2*self.d+3
        self.A=sorted({b**j-z for j in range(a) for z in (0,self.mod)})
        self.w={i:self.W+self.C*i for i in sorted(self.A+[0])}
        assert len(self.A)==2*a and not self.w[self.A[0]] and min(self.w.values())==0
        self.blocks={v:(l,l+self.w[v]-2) for l,v in enumerate(list(self.w)[1:],2)}
        self.n=1+max(r for l,r in self.blocks.values())
        self.gaps=(self.n+1)*self.h-1
        self.N=2*(self.n+2*a)*self.h+2*self.gaps*self.D

    def split(self,v):
        for j in range(self.a):
            if v in (self.b**j,self.b**j-self.mod):
                b=self.b
                p=b**((j-1)%self.a)
                neg=(j==0)+(v<0)
                return [p-self.mod]*neg+[p]*(b-neg)
        raise ValueError(v)

    def check(self,dp):
        for v in self.A:
            out=self.split(v)
            assert len(out)==self.b and sum(out)==v and all(x in self.A for x in out)
            assert sum(self.w[x] for x in out)==self.w[v]+(self.b-1)*self.W
        if dp:
            R={0}
            for _ in range(self.h):
                R={(x+y)%self.mod for x in R for y in self.A}
                assert 0 not in R
            assert any((-v)%self.mod in R for v in self.A)
        assert self.n==2*self.a+self.C*(self.mod-1+self.b**(self.a-1))

def gap(D):
    # A matching consists of nonconsecutive indices 0..2D, with connectors 0,2D.
    # odd path vertices E_i at 1+2i and O_i at 2+2i.
    hist=Counter()
    def rec(j,mask):
        if j>2*D:
            if not mask: return
            covered=mask|(mask<<1)
            for i in range(D):
                if ((covered>>(1+2*i))^(covered>>(2+2*((i+1)%D))))&1:return
            L=bool(mask&1)
            R=bool(mask>>(2*D)&1)
            assert L==R
            hist[L,mask.bit_count()]+=1
            return
        rec(j+1,mask)
        rec(j+2,mask|1<<j)
    rec(0,0)
    mins=[min(z for bit,z in hist if bit==t) for t in (False,True)]
    assert mins[0]==(D+1)//2 and mins[1]==(D+3)//2
    print('gap D, minima without/with both, nonempty matches:',D,mins,sum(hist.values()))

def spiral(D):
    # In the two full-red phases follow the blue mate then the red mate.
    for active in (0,1):
        k=0
        for j in range(D):
            o=(k+1)%D
            if active and o==D-1:
                assert j==D-1
                break
            k=o+active
            assert (k==0)==(j==D-1)
        else: assert not active

def paths(adj,s,t):
    # Enumerate simple directed s->t paths, no recursion and no pruning by length.
    visiting={s}
    stack=[(s,0)]
    while stack:
        v,j=stack[-1]
        if v==t or j==len(adj[v]):
            if v==t: yield tuple(z for z,i in stack)
            visiting.remove(v)
            stack.pop()
        else:
            stack[-1]=(v,j+1)
            w=adj[v][j]
            if w not in visiting:
                visiting.add(w)
                stack.append((w,0))

def core(t):
    # Use -i for L_i and i for R_i. Build actual red components before ordering.
    n=t.n
    a=t.a
    piv=2*a+2
    priv={v:n+j for j,v in enumerate(t.blocks,1)}
    V=[i for i in range(-n-2*a,n+2*a+1) if i]
    adj={i:[] for i in V}
    def edge(i,j):
        adj[i].append(-j)
        adj[-j].append(i)
    for j in range(1,n):edge(j,j+1)
    for v,(l,r) in t.blocks.items():
        edge(r,priv[v])
        edge(priv[v],l)
    parts=[]
    seen=set()
    for v in V:
        if v in seen or len(adj[v])>1:continue
        comp=[]
        while v is not None:
            assert v not in seen
            seen.add(v)
            comp.append(v)
            v=next((j for j in adj[v] if j not in seen),None)
        parts.append(comp)
    assert seen==set(V)
    assert Counter(map(len,parts))=={1:2,2:n-1-4*a,3:4*a}
    for e in ([-1],[n],[-(piv+1),piv]):parts.remove(e)
    order=[[-1],[piv,-(piv+1)],[n]]+[J for J in parts if len(J)==2]
    L=[J for J in parts if len(J)==3 and J[0]<0]
    R=[J for J in parts if len(J)==3 and J[0]>0]
    assert len(L)==len(R)==2*a
    for x,y in zip(L,R):order.extend([x,y])
    linear=[]
    true_pos={}
    brk=set()
    graph={i:[] for i in range(1,n+2*a+1)}
    for q,J in enumerate(order):
        if q:brk.add(len(linear))
        for u in J:
            true_pos[u]=len(linear)+2*t.D*q
            assert (true_pos[u]%2==0)==(u<0)
            linear.append(u)
        for i,j in zip(J,J[1:]):
            graph[max(i,j)].append(-min(i,j))
    assert len(order)==n+1 and len(linear)==len(V)
    assert all(abs(true_pos[i]-true_pos[-i])>=3 for i in V)
    assert true_pos[piv]%2==1 and true_pos[-piv-1]==true_pos[piv]+1
    assert sum(map(len,graph.values()))==n-1+4*a
    # Independent cycle check: remove the designated common arc, test DAG, then
    # enumerate all simple ways to return to it. Its arc is unavailable in the seed.
    assert graph[piv]==[piv+1]
    indeg=Counter(v for u in graph if u!=piv for v in graph[u])
    ready=[u for u in graph if not indeg[u]]
    cnt=0
    while ready:
        u=ready.pop()
        cnt+=1
        if u==piv:continue
        for v in graph[u]:
            indeg[v]-=1
            if indeg[v]==0:ready.append(v)
    assert cnt==len(graph)
    data=Counter((len(path),priv[0] in path) for path in paths(graph,piv+1,piv))
    assert data==Counter((w,v==0) for v,w in t.w.items() if w)
    # With the physical two-defect key in section 5 of the review, the only
    # simple path must hit the common arc. Thus no extra cycle can also fit.
    l,r=t.blocks[0]
    candidates=list(paths(graph,priv[0],r+1))
    assert candidates==[(priv[0],*range(l,r+2))]
    assert len(candidates[0])==t.W+1 and piv in candidates[0]
    # Suppress each active gap, keeping the actual red length as its edge weight.
    ix={j:i for i,j in enumerate(linear)}
    seen=set()
    lengths=[]
    for i in range(len(linear)):
        if i in seen:continue
        j=i
        cnt=0
        while j not in seen:
            seen.update((j,j^1))
            cnt+=1+t.D*(max(j,j^1) in brk)
            j=ix[-linear[j^1]]
        assert j==i and cnt>t.d
        lengths.append(cnt)
    inactive=t.gaps-t.h*sum(j%2 for j in brk)
    assert 2*(inactive*t.D+t.h*sum(lengths))==t.N
    print('core a,b,N; cycle lengths; alternating lengths per core; inactive gaps:',
          t.a,t.b,t.N,sorted(w for w,v in data),sorted(lengths),inactive)


def test_switches(p):
    # A real successor just outside the cutoff, using the same two local edits
    # as in the review. Store a complete core by its offset only.
    k=c=4
    s=p
    eta=2*k+s
    a=p+2
    b=a+2*eta+c
    t=Params(a,b)
    t.check(False)
    assert a*(b-1)==(p+1)*b+2*eta+c
    T=(p+1)*(b-1)+eta-1
    assert T+c<t.h
    for x in range(T+1,T+c+1):
        assert x-eta>=(p+1)*(b-1) and t.h-x-eta>=p+1
    x=T+1
    z=t.h-1-x
    L=t.W-t.C*z
    assert 0<L<t.n
    # The distinguished incomplete core takes the first L directed chain arcs,
    # leaving two letters one-sided. A second core may release one marker by
    # replacing its last return edge by one extra chain edge. This gives the
    # predecessor with four defects and T marks, distance two from the state.
    assert 1<=t.blocks[0][1]<t.n and x>=1 and z>=p+1
    old=[0]*x+[1]*z
    assert sum(t.w[v] for v in old)+L==t.d
    # Keep s distinct complete cores with zero offset untouched.
    groups=[list(range(s+i*(b-1),s+(i+1)*(b-1)))+[x+i] for i in range(p+1)]
    assert len({j for G in groups for j in G})==(p+1)*b
    assert s+(p+1)*(b-1)<=x
    masks=list(product((0,1),repeat=p+1))
    for bits in masks:
        new=old[:]
        for G,bit in zip(groups,bits):
            if bit:
                for i,v in zip(G,t.split(1)):new[i]=v
        assert new[:s]==old[:s]
        assert sum(t.w[v] for v in new)+L==t.d
        assert new.count(0)==x-(b-1)*sum(bits)
        assert not any(bits) or new.count(0)<=T
    # Nontrivial monomial restrictions are partial assignments of <=p bits.
    checked=0
    for j in range(p+1):
        for slots in combinations(range(p+1),j):
            for vals in product((0,1),repeat=j):
                assert sum((-1)**sum(bits) for bits in masks if
                           tuple(bits[i] for i in slots)==vals)==0
                checked+=1
    print('order,a,b,marks,threshold,faces tested:',p,a,b,x,T,checked)

if __name__=='__main__':
    for d in range(6):gap(2*d+3)
    for a,b in [(2,2),(2,3),(3,2),(2,22)]:
        t=Params(a,b)
        t.check(True)
        spiral(t.D)
        core(t)
    for p in range(7):test_switches(p)

