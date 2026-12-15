"""Rooted one-hole matching tables and local perturbations, blue_width.md."""
from collections import defaultdict


def bits(n):
    while n:
        a=n&-n
        yield a.bit_length()-1
        n^=a


def cross(A,B):
    """Sign for concatenating the sorted list of A and that of B."""
    return (-1)**(sum((B&((1<<i)-1)).bit_count() for i in bits(A))%2)


def untie(groups):
    bad=set()
    for group in groups:
        for i,(a,b,x,y) in enumerate(group):
            for c,d,z,w in group[:i]:
                if a==c:
                    raise ValueError("repeated slope")
                k,r=divmod(d-b,a-c)
                if r==0 and k>=0:
                    bad.add(k)
    r=0
    while r in bad:
        r+=1
    return r


class Regions:
    def __init__(self,n,blue,tree):
        self.n=n
        self.m=len(blue)
        self.N=n+len(blue)
        self.items=[(1<<x)|(1<<y) for x,y in blue]+[1<<i for i in range(n)]
        self.rows=[0]*n
        for e,x in enumerate(self.items):
            for v in bits(x):
                self.rows[v]|=1<<e
        self.child=[None]*self.N
        self.above={}
        self.depth={}
        self._build(tree)
        self.root=len(self.child)-1
        self.table=[]
        self.leaves=[]
        self.boundary=[]
        self.cover=[]
        self.scores=[0]*self.N
        self.q=[]
        for i in range(len(self.child)):
            self._prepare(i)
        self.width=max(map(len,self.boundary))
        self.height=max(self.depth.values())
        if self.leaves[-1].bit_count()!=self.N:
            raise ValueError("not a full leaf tree")

    def _build(self,tree):
        pending=[(tree,0,False)]
        finished=[]
        while pending:
            item,d,closing=pending.pop()
            if type(item)==int:
                i=item
            elif not closing:
                l,r=item
                pending.extend(((None,d,True),(r,d+1,False),(l,d+1,False)))
                continue
            else:
                r=finished.pop()
                l=finished.pop()
                i=len(self.child)
                self.child.append((l,r))
                self.above[l]=i,0
                self.above[r]=i,1
            self.depth[i]=d
            finished.append(i)
        assert len(finished)==1 and finished[0]==len(self.child)-1

    def ancestors(self,i):
        rev=[]
        while i in self.above:
            i,h=self.above[i]
            rev.append((i,h))
        return rev[::-1]

    def merge(self,i,l,r):
        a,b=self.child[i]
        if l>=len(self.cover[a]) or r>=len(self.cover[b]):
            return None
        L,R=self.cover[a][l],self.cover[b][r]
        if L&R: return None
        U=L|R
        if self.cover[i][0]&~U:
            return None
        s=sum(1<<j for j,x in enumerate(self.boundary[i]) if U>>x&1)
        assert self.cover[i][s]==U
        return s,cross(L,R)

    def entry(self,i,z,u,v):
        return self.table[i].get((z,v),{}).get(u)

    def _prepare(self,i):
        if i<self.N:
            L=1<<i
        else:
            a,b=self.child[i]
            L=self.leaves[a]|self.leaves[b]
        self.leaves.append(L)
        I=sum(1<<j for j,S in enumerate(self.rows) if S&L and not S&~L)
        D=[j for j,S in enumerate(self.rows) if S&L and S&~L]
        self.boundary.append(D)
        U=[I|sum(1<<D[j] for j in bits(m)) for m in range(1<<len(D))]
        self.cover.append(U)
        tab={(i,s):{s:(0,0,1)} for s in range(len(U))}
        self.table.append(tab)
        if i<self.N:
            whole={}
            for s,v in enumerate(U):
                if not v:
                    whole[s]=(0,0,1)
                if i<self.m and v==self.items[i]:
                    whole[s]=(0,1<<i,1)
            tab[None,0]=whole
            self.q.append(None)
            return
        # At most one child contains a hole.
        A,B=self.table[a],self.table[b]
        pairs=[(t,Z,B[None,0]) for t,Z in A.items()]
        pairs.extend((t,A[None,0],Z) for t,Z in B.items() if t!=(None,0))
        groups=defaultdict(list)
        k=len(self.boundary[a])
        for t,Left,Right in pairs:
            for l,(sl,ml,gl) in Left.items():
                for r,(sr,mr,gr) in Right.items():
                    state=self.merge(i,l,r)
                    if state is None: continue
                    s,sign=state
                    groups[t,s].append((l|(r<<k),sl+sr,ml|mr,gl*gr*sign))
        q=untie(groups.values())
        self.q.append(q)
        tab[None,0]={}
        for (t,s),g in groups.items():
            tab.setdefault(t,{})[s]=max((x*q+y,m,sig) for x,y,m,sig in g)
        for j,child in enumerate((a,b)):
            for e in bits(self.leaves[child]):
                for h,v in enumerate(self.boundary[child]):
                    if self.items[e]>>v&1:
                        self.scores[e]+=q<<(h+j*k)
