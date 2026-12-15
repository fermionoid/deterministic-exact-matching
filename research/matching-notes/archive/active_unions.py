"""Parameterised union DP. Edge = (u,v,red), vertices 0..vcount-1.
Use networkx for ordinary cardinality matching. Pure Python when given a matching oracle.
"""
from itertools import combinations
from functools import lru_cache

def bits(mask):
    while mask:
        a=mask&-mask
        yield a.bit_length()-1
        mask-=a

def size(x):return bin(x).count("1")

class UnionDP:
    def __init__(self,vcount,edges,forest,pm_oracle=None):
        self.v=vcount
        assert vcount%2==1 and vcount>0
        self.full=(1<<vcount)-1
        self.E=list(edges)
        self.F=frozenset(forest)
        self.ends=[];self.adj=[0]*vcount
        self.base=[{} for _ in range(vcount)]
        for i,(u,v,c) in enumerate(self.E):
            assert 0<=u<vcount and 0<=v<vcount and u!=v and c in (0,1)
            self.ends.append((1<<u)|(1<<v))
            self.adj[u]|=1<<v
            self.adj[v]|=1<<u
            if i in self.F:
                assert v not in self.base[u]
                self.base[u][v]=self.base[v][u]=i
        seen=set()
        for x in range(vcount):
            if x in seen:continue
            seen.add(x);q=[(x,-1)]
            for u,p in q:
                for y in self.base[u]:
                    if y==p:continue
                    assert y not in seen,"base must be a forest"
                    seen.add(y);q.append((y,u))
        if pm_oracle is None:
            import networkx as nx
            G=nx.Graph();G.add_nodes_from(range(vcount))
            G.add_edges_from((x,y) for x,y,c in self.E)
            def pm_oracle(s):
                return 2*len(nx.max_weight_matching(G.subgraph(list(bits(s))),maxcardinality=True))==size(s)
        self.pm=lru_cache(None)(pm_oracle)
        self.factor=lru_cache(None)(self.forest_pm)
        self.expose=lru_cache(None)(self.holes)
        assert self.U(self.full)==self.full,"inactive vertices present"
        self.K={}
        for i,m in enumerate(self.ends):
            if i not in self.F and self.expose(self.full^m):
                self.K[i]=self.full^self.U(self.full^m)

    def holes(self,s):
        return sum(1<<x for x in bits(s) if self.pm(s^(1<<x)))
    def U(self,s):
        d=self.expose(s);u=d
        for x in bits(d):u|=self.adj[x]
        return u&s
    def forest_pm(self,s):
        M=[]
        while s:
            for u in bits(s):
                p=[(v,i) for v,i in self.base[u].items() if s>>v&1]
                if len(p)<=1:break
            if not p:return None
            assert len(p)==1
            v,i=p[0];M.append(i);s^=self.ends[i]
        return (sum(self.E[i][2] for i in M),tuple(M))
    def fits(self,k,h=None):
        if k>=self.v//2:return True
        for A in combinations(self.K,k+1):
            s=self.full if h is None else self.full^(1<<h)
            for i in A:
                if self.ends[i]&~s:break
                s^=self.ends[i]
            else:
                if all(self.K[i]&~self.K[j] and self.K[j]&~self.K[i] for i,j in combinations(A,2)):
                    if (self.expose(s) if h is None else self.pm(s)):return False
        return True
    def truncated(self,k):
        S={0}
        for _ in range(min(k,self.v//2)):
            after=S|{s|m for s in S for m in self.K.values()}
            if len(after)==len(S):break
            S=after
        tab={s:{} for s in S};tab[0][0]=()
        out={}
        for s in sorted(S,key=size):
            if not tab[s]:continue
            for i,m in self.K.items():
                y=s|m
                if y not in S or self.ends[i]&s:continue
                a=self.factor(y^s^self.ends[i])
                if a is None:continue
                c,edges=a
                for r,M in tab[s].items():tab[y].setdefault(r+c+self.E[i][2],M+(i,)+edges)
            for h in bits(self.full^s):
                a=self.factor(self.full^s^(1<<h))
                if a is None:continue
                c,edges=a
                for r,M in tab[s].items():out.setdefault((h,r+c),M+edges)
        return out
