"""From an undirected EM instance to a singularity question, not a decision algorithm.
See anchored_switch.md. Only standard-library dependencies. Each undirected edge
is a triple (endpoint, endpoint, red bit); input vertices are 0,...,order-1.
"""
from fractions import Fraction as F
from operator import index

def invert_cycles(mate1, mate2):
    """Inverse of a nonsingular union of two oriented weighted perfect matchings.
    mate1[u] = (v,A[u,v]), and similarly mate2. Return None if singular.
    """
    N=len(mate1)
    # Solving row u gives x_{mate2[u]} in terms of x_{mate1[u]} and rhs[u].
    step=[None]*N
    for u in range(N):
        i,a=mate1[u]
        j,b=mate2[u]
        step[i]=(j,-F(a)/b,u,F(1)/b)
    zero=F(0)
    res=[[zero]*N for _ in range(N)]
    seen=set()
    for i in range(N):
        if i in seen:
            continue
        path=[]
        j=i
        while j not in seen:
            seen.add(j)
            path.append(j)
            j=step[j][0]
        assert i==j
        # Solve the single return equation at i.
        factor=F(1)
        for h in reversed(path):
            _,a,u,b=step[h]
            res[i][u]=b*factor
            factor*=a
        if factor==1:
            return None
        res[i]=[c/(1-factor) for c in res[i]]
        for h in path[:-1]:
            j,a,u,b=step[h]
            res[j]=[a*c for c in res[h]]
            res[j][u]+=b
    return res

def paired(wires, N):
    adj=[None]*N
    for u,v,a in wires:
        assert u!=v and a and adj[u] is None and adj[v] is None
        adj[u]=(v,a)
        adj[v]=(u,-a)
    assert all(adj)
    return adj

def entry(u,A,v):
    return sum(a*A[i][j]*b for i,a in u for j,b in v)

class Network:
    """Compressed, linear number of two-way swaps. Trivial cases are prechecked."""
    def __init__(self,order,edges,target,side=None):
        N=index(order)
        self.edges=[tuple(map(index,e)) for e in edges]
        self.n=n=N//2
        self.m=m=len(self.edges)
        self.r=r=index(target)
        if N<2 or N%2 or not 0<=r<=n or m<n:
            raise ValueError("precheck order, target and edge count")
        side=None if side is None else tuple(map(index,side))
        if side is not None and (len(side)!=N or set(side)!={0,1} or sum(side)!=n):
            raise ValueError("unbalanced bipartition")
        self.side=side
        groups=[[] for _ in range(N)]
        owner=[]
        for u,v,c in self.edges:
            if not (0<=u<N and 0<=v<N and u!=v and c in (0,1)):
                raise ValueError("remove loops and check edge list")
            if side is not None and side[u]==side[v]:
                raise ValueError("not a bipartition")
            for a in (u,v):
                groups[a].append(len(owner))
                owner.append(a)
        if any(not g for g in groups):
            raise ValueError("isolated vertex")
        self.groups=groups
        marks=[g[0] for g in groups]
        rest=[x for g in groups for x in g[1:]]
        self.Q=[]
        self.moves=[]
        def star(group):
            self.moves.extend((group[0],i) for i in group[1:])
        for group in groups:
            star(group)
        self.first=len(self.moves)
        for channels in [marks,rest]:
            if side is None:
                self.Q.extend(zip(channels[::2],channels[1::2]))
                star(channels)
            else:
                a,b=([i for i in channels if side[owner[i]]==s] for s in [0,1])
                assert len(a)==len(b)
                self.Q.extend(zip(a,b))
                star(a)
        a=m+1
        self.offset=(n-1)*a+r
        self.weight=[-self.offset]+[a]*(n-1)+[n*a+m+1]*(m-n)
        pos=[[] for _ in owner]
        self.color=[]
        def ports(i):
            z=len(self.color)
            c=0 if side is None else side[owner[i]]
            self.color.extend([c,1-c])
            pos[i].append(z)
            return z
        self.switch=[(ports(i),ports(j)) for i,j in self.moves]
        self.Z=[(i,i+1,1) for i in range(0,len(self.color),2)]
        for i,path in enumerate(pos):
            if not path:
                z=ports(i)
                self.Z.append((z,z+1,1))
        self.N=len(self.color)
        self.W=[(pos[2*i][0],pos[2*i+1][0],1<<c)
                for i,(_,_,c) in enumerate(self.edges)]
        self.W.extend((i+1,j,1) for path in pos for i,j in zip(path,path[1:]))
        self.marker=len(self.W)
        self.W.extend((pos[i][-1]+1,pos[j][-1]+1,F(2)**a)
                      for (i,j),a in zip(self.Q,self.weight))
        self.basis=None

    def wires(self,chosen=()):
        """Yield weighted oriented matchings W,Z for selected indices relative to basis."""
        active=set(chosen)
        w,z=self.W.copy(),self.Z.copy()
        for i in active:
            if i==len(self.moves):
                u,v,a=w[self.marker]
                w[self.marker]=(u,v,-a)
            elif 0<=i<len(self.moves):
                u,v=self.switch[i]
                z[2*i:2*i+2]=[(u,v+1,1),(v,u+1,1)]
            else:
                raise IndexError(i)
        return paired(w,self.N),paired(z,self.N)

    def factors(self):
        """Make the all-straight state invertible, then output inverse and switch columns."""
        if self.basis is None:
            A=invert_cycles(*self.wires())
            if A is None:
                u,v,a=self.W[self.marker]
                self.W[self.marker]=(u,v,-a)
                A=invert_cycles(*self.wires())
            assert A is not None
            D=[([(u,-1),(v,1)],[(u+1,1),(v+1,-1)]) for u,v in self.switch]
            u,v,a=self.W[self.marker]
            D.append(([(u,-2*a)],[(v,1)]))
            self.basis=A,D
        return self.basis

    def matrix(self,bipartite=False):
        """H, or ordinary G for bipartite input. Last index (pair) controls marker."""
        A,D=self.factors()
        if bipartite:
            if self.side is None:
                raise ValueError("give a bipartition first")
            # A means the inverse of [[0,B],[-B^T,0]]. Its 1,0 block is B^-1.
            pairs=[]
            for u,v in D:
                if self.color[u[0][0]]:
                    u,v=v,[(i,-a) for i,a in u]
                assert all(self.color[i]==0 for i,_ in u)
                assert all(self.color[j]==1 for j,_ in v)
                pairs.append((u,v))
            return [[int(i==j)+entry(v,A,u) for j,(u,_) in enumerate(pairs)]
                    for i,(_,v) in enumerate(pairs)]
        cols=[c for pair in D for c in pair]
        return [[entry(u,A,v)+int(i%2==1 and j==i-1)-int(i%2==0 and j==i+1)
                 for j,v in enumerate(cols)] for i,u in enumerate(cols)]

    def profile(self,chosen):
        """Compressed circuit data. Signs are omitted. First circuit contains marker."""
        active=set(chosen)
        def links():
            tokens=list(range(2*self.m))
            for i,(u,v) in enumerate(self.moves):
                if i in active:
                    tokens[u],tokens[v]=tokens[v],tokens[u]
            return [(tokens[u]//2,tokens[v]//2) for u,v in self.Q]
        return components(self.m,links())

    def recover(self,chosen):
        """Read off the input perfect matching, checking the red count independently."""
        edges,q=self.profile(chosen)[0]
        vertices=sorted(v for i in edges for v in self.edges[i][:2])
        if q!=set(range(self.n)) or vertices!=list(range(2*self.n)) or sum(
                self.edges[i][2] for i in edges)!=self.r:
            raise ValueError("the marker circuit does not encode an answer")
        return sorted(edges)

    def witness(self,matching):
        """Given a matching of edge IDs, find a singular set by successive merges."""
        ids=set(matching)
        if len(ids)!=self.n or not ids<=set(range(self.m)) or sorted(
            v for i in ids for v in self.edges[i][:2])!=list(range(2*self.n)) or sum(
                self.edges[i][2] for i in ids)!=self.r:
            raise ValueError("not a target perfect matching")
        active={i for i,(_,v) in enumerate(self.moves[:self.first]) if v//2 in ids}
        for i in range(self.first,len(self.moves)):
            if len(self.profile(active|{i}))<len(self.profile(active)):
                active.add(i)
        assert len(self.profile(active))==1+(self.m>self.n)
        self.factors()
        if invert_cycles(*self.wires(active)) is not None:
            active.add(len(self.moves))
        assert self.recover(active)==sorted(ids)
        return active

def components(m,links):
    """Connected components after contracting the m input pairs."""
    adj=[[] for _ in range(m)]
    for i,(u,v) in enumerate(links):
        adj[u].append((v,i))
        adj[v].append((u,i))
    result=[]
    seen=set()
    for start in [links[0][0]]+list(range(m)):
        if start in seen:
            continue
        sub,q,stack=set(),set(),[start]
        while stack:
            u=stack.pop()
            if u not in seen:
                sub.add(u)
                seen.add(u)
                for v,j in adj[u]:
                    stack.append(v)
                    q.add(j)
        result.append((sub,q))
    return result
