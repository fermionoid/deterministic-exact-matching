"""Build graphs and exact matching witnesses from joint_extension_quadratic.md."""
from collections import Counter
from itertools import product

class WitnessGraph:
    def __init__(self,b):
        assert b>=6 and b%2==0
        m=self.m=b-1
        q=self.q=b*b-1
        A=self.A=(1,2,b,2*b)
        T=self.T=[{0:()}]
        for s in range(1,m+1):
            R={(x+a)%q:S+(a,) for x,S in T[-1].items() for a in A}
            assert 0 not in R
            T.append(R)
        assert set(range(q))-T[m].keys()=={0}
        assert set(range(q))-T[m-1].keys()=={0}|{q-a for a in A}
        a=T[m][-m%q]
        L=26
        steps=[[(i+1)%q]*L for i in range(q)]
        special={}
        for j,w in enumerate(a):
            g=j*(b+1)
            d=1+2*(w-1)
            special[g]=(g+d)%q
            for k in range(d):
                i=(g+k)%q
                steps[i].pop()
        for g,z in special.items():steps[g].append(z)
        # Euler circuit with special tags
        walk=[]
        stack=[(0,False)]
        while stack:
            u,_=stack[-1]
            if steps[u]:
                t=steps[u].pop()
                flag=u in special
                if flag:assert special.pop(u)==t
                stack.append((t,flag))
            else:walk.append(stack.pop())
        walk.reverse()
        assert walk[0][0]==walk[-1][0]==0
        n=self.n=len(walk)-1
        self.r=n//2
        assert n%2==0 and self.r%q==2*m%q
        self.g=[t for t,f in walk[:-1]]
        self.special=[i for i,(t,f) in enumerate(walk[1:]) if f]
        self.S=set(self.special)
        assert len(self.S)==m
        self.rows=[[] for _ in range(q)]
        for i,x in enumerate(self.g):self.rows[x].append(i)
        assert all(22<=len(x)<=27 for x in self.rows)
        self.invtwo=pow(2,-1,q)
        for i in range(n):
            assert self.kind(i,i,0)=='old'
            assert self.kind(i,(i+1)%n,1)=='old'
        assert len({(c+2*(a-1))%q for c,a in product((0,1),(0,)+A)})==10

    def kind(self,x,y,c):
        d=(self.g[y]-self.g[x]-c)%self.q
        if d==0:return 'old'
        if x not in self.S:return 'opens'
        a=(1+self.invtwo*d)%self.q
        if a in self.A:return 'old'
        return 'opens' if a else 'joint'

    def plan(self,edge=None):
        # Dictionary of row -> (destination group, colour)
        q,m,g=self.q,self.m,self.g
        Y={};P=[0]*q
        out=Counter()
        def put(x,d,c):
            assert x not in Y
            Y[x]=((g[x]+d)%q,c)
            out[g[x]]+=1
            for j in range(min(0,d),max(0,d)):P[(g[x]+j)%q]+=1 if d>0 else -1
        specials=self.special
        if edge is None:
            modes=[0]*m
        else:
            x,y,c=edge
            assert self.kind(x,y,c)=='opens'
            d=(g[y]-g[x])%q
            put(x,d,c)
            z=self.invtwo*(d-c)+(x in self.S)
            specials=[w for w in specials if w!=x]
            modes=self.T[len(specials)][-z%q]
        for x,a in zip(specials,modes):put(x,2*(a-1),0)
        count,rem=divmod(self.r+sum(P)-sum(c for h,c in Y.values()),q)
        assert rem==0
        t=[count-p for p in P]
        assert all(0<=t[j]<=len(group)-out[j] for j,group in enumerate(self.rows))
        assert sum(t)+sum(c for h,c in Y.values())==self.r
        inc=Counter(h for h,c in Y.values())
        assert all(inc[j]+t[j-1]==out[j]+t[j] for j in range(q))
        return Y,t

    def witness(self,edge=None):
        Y,t=self.plan(edge)
        R=[list(G) for G in self.rows]
        E=[]
        if edge is not None:
            x,y,c=edge
            assert Y.pop(x)==(self.g[y],c)
            R[self.g[y]].remove(y);E.append(edge)
        for i in range(self.n):
            if edge is not None and i==edge[0]:continue
            if i in Y:j,c=Y[i]
            else:
                a=self.g[i]
                c=int(t[a]>0)
                t[a]-=c
                j=(a+c)%self.q
            E.append((i,R[j].pop(),c))
        assert len({x for x,y,c in E})==len({y for x,y,c in E})==len(E)==self.n
        assert sum(c for x,y,c in E)==self.r
        tags=Counter(self.kind(*e) for e in E)
        assert tags['joint']==self.m*(edge is None)
        assert tags['opens']==(edge is not None)
        return E

    def test(self,thorough=False):
        self.witness()
        checks=Counter()
        for group in self.rows:
            for x in {group[-1] if group[0] in self.S else group[0]} | (set(group)&self.S):
                for targets in self.rows:
                    y=targets[0]
                    for c in (0,1):
                        k=self.kind(x,y,c)
                        checks[k]+=1
                        if k!='opens':continue
                        if thorough:self.witness((x,y,c))
                        else:self.plan((x,y,c))
        return checks

if __name__=='__main__':
    for b in [6,8,10,12,14]:
        G=WitnessGraph(b)
        print(b,G.n,G.r,G.m,G.test(b==6),flush=True)
