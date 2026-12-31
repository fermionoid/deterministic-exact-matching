"""Generate the ordinary slot graph. Test via general matching and decode, not equation DP."""
from collections import defaultdict,Counter,deque
from itertools import combinations
from random import Random
from functools import lru_cache

def maximum(adj,excluded=frozenset()):
    # Edmonds BFS with blossom contraction. Excluded vertices have sentinel -2.
    n=len(adj)
    mate=[-2 if i in excluded else -1 for i in range(n)]
    for i in range(n):
        if mate[i]==-1:
            for j in adj[i]:
                if mate[j]==-1:
                    mate[i]=j
                    mate[j]=i
                    break
    def augment(start):
        parent=[-1]*n
        base=list(range(n))
        outer={start}
        Q=deque([start])
        def lca(a,b):
            seen=set()
            while True:
                a=base[a]
                seen.add(a)
                if mate[a]<0:break
                a=parent[mate[a]]
            while base[b] not in seen:b=parent[mate[base[b]]]
            return base[b]
        def side(x,y,o,inside):
            while base[x]!=o:
                inside.update((base[x],base[mate[x]]))
                parent[x]=y
                y=mate[x]
                x=parent[y]
        while Q:
            v=Q.popleft()
            for u in adj[v]:
                if mate[u]==-2 or mate[v]==u or base[u]==base[v]:continue
                if u in outer:
                    o=lca(u,v)
                    inside=set()
                    side(u,v,o,inside);side(v,u,o,inside)
                    for i in range(n):
                        if base[i] in inside:
                            base[i]=o
                            if i not in outer:outer.add(i);Q.append(i)
                elif parent[u]==-1:
                    parent[u]=v
                    if mate[u]==-1:
                        while u!=-1:
                            v=parent[u]
                            w=mate[v]
                            mate[v]=u
                            mate[u]=v
                            u=w
                        return
                    outer.add(mate[u]);Q.append(mate[u])
    for i in range(n):
        if mate[i]==-1:augment(i)
    assert all(j<0 or (j in adj[i] and mate[j]==i) for i,j in enumerate(mate))
    return mate

def indices(S):
    return [i for i in range(S.bit_length()) if S>>i&1]

def across(i,j,I,J):
    return ((I>>i&1) and (J>>j&1)) or ((I>>j&1) and (J>>i&1))

class Slots:
    def __init__(self,n,E,M,tree,k):
        self.E=set(E)
        self.n=n
        self.adj=[]
        self.rows=[]
        self.bounds={}
        self.bags=defaultdict(set)
        self.leaves={}
        self.cross={}
        self.vars={}
        self.records={}
        self.owner={}
        F=(1<<n)-1
        D=12*k
        nb=[0]*n
        for i,j in E:
            nb[i]|=1<<j;nb[j]|=1<<i
        def var(name,I,J):
            m=sum(bool(across(i,j,I,J)) for i,j in M)
            self.cross[name]=(I,J)
            self.bounds[name]=(max(0,m-D),m+D)
            return name
        def build(t):
            if type(t)==int:
                S=1<<t
                x=('x',S,S)
                self.bounds[x]=(0,1)
                self.rows.append((S,[(x,1)],1,t))
                return S,{S:x}
            L,X=build(t[0])
            R,Y=build(t[1])
            S=L|R
            self.owner[L]=self.owner[R]=S
            self.records[S]=(L,R)
            Iall=defaultdict(int)
            for i in indices(S):
                Iall[nb[i]&~S]|=1<<i
            parent={I:var(('x',S,I),I,F^S) for I in Iall.values()}
            if S==F:
                for name in parent.values():self.bounds[name]=(0,0)
            Yp=defaultdict(list)
            parts={}
            for child,table in ((L,X),(R,Y)):
                for I,x in table.items():
                    y=var(('y',child,I),I,F^S)
                    K=next(J for J in parent if I&J)
                    assert I&~K==0
                    Yp[K].append((y,-1))
                    parts[I]=[(y,1),(x,-1)]
            for I in X:
                for J in Y:
                    pattern={tuple(sorted((i,j))) in self.E for i in indices(I) for j in indices(J)}
                    assert len(pattern)==1
                    if True in pattern:
                        z=var(('z',S,I,J),I,J)
                        parts[I].append((z,1));parts[J].append((z,1))
            for terms in parts.values():self.rows.append((S,terms,0,None))
            for K,x in parent.items():self.rows.append((S,[(x,1)]+Yp[K],0,None))
            return S,parent
        assert build(tree)[0]==F
        def vertex():
            self.adj.append([])
            return len(self.adj)-1
        def edge(i,j):
            self.adj[i].append(j);self.adj[j].append(i)
        occ=defaultdict(list)
        self.empty=0
        for S,terms,rhs,t in self.rows:
            B=rhs
            for u,sign in terms:
                l,r=self.bounds[u]
                B+=-l if sign==1 else r
            assert B>=0
            if not B:self.empty+=1
            slots=[vertex() for _ in range(B)]
            self.bags[S].update(slots)
            if t is not None:
                assert B==1
                self.leaves[t]=slots[0]
            for u,sign in terms:
                occ[u].append((sign,S,slots))
        for name,entries in occ.items():
            l,r=self.bounds[name]
            if not r-l:continue
            assert len(entries)==2
            (a,I,ui),(b,J,uj)=sorted(entries,reverse=True)
            assert a==1 and (b==1)==(name[0]=='z')
            assert I==J or self.owner.get(I)==J or self.owner.get(J)==I
            aux=[]
            for _ in range(r-l):
                i=vertex()
                j=vertex() if b==1 else i
                if i!=j:edge(i,j)
                self.bags[I].update([i,j]);self.bags[J].update([i,j])
                for v in ui:edge(i,v)
                for v in uj:edge(j,v)
                aux.append(i)
            self.vars[name]=(aux,set(ui))
        sets=[set() for _ in self.adj]
        for a,bag in self.bags.items():
            for i in bag:sets[i].add(a)
        for i,row in enumerate(self.adj):
            assert all(sets[i]&sets[j] for j in row)
            assert len(sets[i])==1 or (len(sets[i])==2 and any(self.owner.get(s) in sets[i] for s in sets[i]))
    def check(self,T):
        P=maximum(self.adj,{self.leaves[i] for i in T})
        if -1 in P:return False
        sol={u:l for u,(l,r) in self.bounds.items()}
        for name,(aux,pos) in self.vars.items():
            sol[name]+=sum(P[j] in pos for j in aux)
        for a,terms,rhs,t in self.rows:
            assert sum(sol[u]*sign for u,sign in terms)==rhs-int(t in T)
        # Route still-open concrete vertices via z at the relevant node.
        active=set(range(self.n))-set(T)
        chosen=[]
        for a in self.records:
            for name,z in sol.items():
                if name[0]!='z' or name[1]!=a:continue
                _,_,I,J=name
                for _ in range(z):
                    i=next(i for i in active if I>>i&1)
                    j=next(j for j in active if J>>j&1)
                    active.remove(i);active.remove(j)
                    chosen.append(tuple(sorted((i,j))))
        assert not active and set(chosen)<=self.E
        return True

def balance(I):
    if len(I)==1:return I[0]
    z=len(I)//2
    return balance(I[:z]),balance(I[z:])

def direct(n,E,T):
    @lru_cache(None)
    def go(S):
        if not S:return 0
        i=S[0]
        return max([go(S[1:])]+[1+go(S[1:j]+S[j+1:]) for j in range(1,len(S)) if (i,S[j]) in E])
    return go(tuple(i for i in range(n) if i not in T))

def small():
    rng=Random(8003)
    stats=Counter()
    for n in [4,6,8]:
        for a in range(8):
            E={e for e in combinations(range(n),2) if rng.random()<.47}
            adj=[[j for j in range(n) if tuple(sorted((i,j))) in E] for i in range(n)]
            mate=maximum(adj)
            M=[(i,j) for i,j in enumerate(mate) if i<j]
            assert len(M)==direct(n,E,())
            k=1+int(a==0)
            if n-2*len(M)>2*k:continue
            seq=list(range(n));rng.shuffle(seq)
            A=Slots(n,E,M,balance(seq),k)
            stats['graphs']+=1
            stats['empty rows']+=A.empty
            stats['largest']=max(stats['largest'],len(A.adj))
            for j in range(0,2*k+1,2):
                for T in combinations(range(n),j):
                    y=direct(n,E,T)*2==n-j
                    assert A.check(T)==y,(n,E,M,T)
                    stats['yes' if y else 'no']+=1
    print(dict(stats),flush=True)

def big():
    n=28
    E=list(combinations(range(n),2))
    M=[(i,i+14) for i in range(14)]
    tree=balance(list(range(14))),balance(list(range(14,28)))
    A=Slots(n,E,M,tree,1)
    assert max(l for l,r in A.bounds.values())==2
    print('large',len(A.adj),'max bag',max(map(len,A.bags.values())),
          'positive lower bounds',[(u[0],l,r) for u,(l,r) in A.bounds.items() if l],flush=True)
    for T in [(),(0,1),(0,14),(14,27)]:
        assert A.check(T)
    print('positive shifts decoded',flush=True)

if __name__=='__main__':
    small()
    big()
