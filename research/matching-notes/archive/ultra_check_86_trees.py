"""Explicit tree constructions only for round 86. No imports from mainline."""
from collections import deque
from itertools import combinations, permutations, product
from random import Random
from math import factorial


def parity(p):
    if sorted(p)!=list(range(len(p))):raise AssertionError("not a perfect matching")
    seen=bytearray(len(p))
    cycles=0
    for x in range(len(p)):
        if seen[x]:continue
        cycles+=1
        while not seen[x]:
            seen[x]=1
            x=p[x]
    return (-1)**(len(p)-cycles)


class Tree:
    # A local port is (offset,other tree id).
    def __init__(self,left_major):
        self.major=int(not left_major)
        self.shore=[]
        self.edges=[]
        self.ports={}
    def vertex(self,t):
        self.shore.append(t)
        return len(self.shore)-1
    def extend(self,v,red=False):
        w=self.vertex(1-self.shore[v])
        self.edges.append((v,w,int(red)))
        return w
    def all_ports(self):
        # Determine the matching after reserving one external endpoint
        # by repeatedly forcing leaf edges, without any path formulas.
        n=len(self.shore)
        assert len(self.edges)==n-1
        adj=[{} for _ in range(n)]
        for (i,j,c) in self.edges:
            assert self.shore[i]!=self.shore[j] and j not in adj[i]
            adj[i][j]=adj[j][i]=c
        assert len(set(self.ports.values()))==len(self.ports)
        assert all(self.shore[v]==self.major for v in self.ports.values())
        assert max(len(x)+(i in self.ports.values()) for i,x in enumerate(adj))==3
        covered=set()
        L=[i for i,v in enumerate(self.shore) if v==0]
        R=[i for i,v in enumerate(self.shore) if v==1]
        assert len(L)-len(R)==1-2*self.major
        rng=Random(86+self.major)
        rng.shuffle(L)
        rng.shuffle(R)
        self.lpos={x:i for i,x in enumerate(L)}
        self.rpos={x:i for i,x in enumerate(R)}
        self.matches={}
        for tag,port in self.ports.items():
            edges=[set(row) for row in adj]
            alive=set(range(n))
            leaves=deque(i for i,e in enumerate(edges) if len(e)==1)
            def erase(a):
                alive.remove(a)
                for b in edges[a]:
                    edges[b].remove(a)
                    if len(edges[b])==1:leaves.append(b)
                edges[a].clear()
            erase(port)
            match=[]
            red=0
            while leaves:
                x=leaves.popleft()
                if x not in alive:continue
                assert len(edges[x])==1
                y,=edges[x]
                red+=adj[x][y]
                covered.add((min(x,y),max(x,y)))
                if self.shore[x]:x,y=y,x
                match.append((self.lpos[x],self.rpos[y]))
                erase(x)
                erase(y)
            assert not alive
            assert red==self.expected[tag[0]]
            # Compute local sign by adding a new dummy vertex at the end
            # of the minority shore, adjacent only to the selected port.
            aug=[None]*max(len(L),len(R))
            for u,v in match:aug[u]=v
            if self.major:
                pos=self.rpos[port]
                aug[-1]=pos
            else:
                pos=self.lpos[port]
                aug[pos]=len(R)
            self.matches[tag]=(match,pos,parity(aug))
        assert covered=={(min(a,b),max(a,b)) for a,b,_ in self.edges}
        return len(L),len(R)


def build(B,repair):
    M=B*B-1
    A=(0,1,B,1-M,B-M)
    h=2*B-3
    J=M+B+1 if repair else M+1
    row=Tree(True)
    core=[row.vertex(0)]
    for j in range(8):core.append(row.extend(core[-1]))
    for a,v in zip(A,core[::2]):
        if M+a>J:raise ValueError(("red demand, odd slots",M+a,J))
        for i in range(1,2*J):
            v=row.extend(v,i%2==1 and (i+1)//2<=M+a)
        for j in range(h):
            if j:v=row.extend(v)
            v=row.extend(v)
            row.ports[a,j]=v
    row.expected={a:M+a for a in A}
    col=Tree(False)
    v=col.vertex(1)
    for i,a in product(range(h),A):
        if col.ports:v=col.extend(col.extend(v))
        col.ports[a,i]=v
    col.expected={a:0 for a in A}
    return h,A,row,col


def test(B=14):
    try:build(B,False)
    except ValueError as exc:print("frozen",exc)
    else:raise AssertionError("frozen capacity check")
    h,A,row,col=build(B,True)
    rl,rr=row.all_ports()
    cl,cr=col.all_ports()
    n=h*(rl+rr+cl+cr)
    e=h*(len(row.edges)+len(col.edges))+5*h*h
    assert n==h*(10*(B*B+B)+20*h-2) and e==n-2*h+5*h*h
    print("corrected B,h,V,E,shores,ports",B,h,n,e,(rl,rr),(cl,cr),len(row.matches),len(col.matches))
    # Full physical matching in a retained submatrix. No compression of
    # path edges, and no assumption about local signs when checking parity.
    def full_sign(I,J,pi,alpha):
        l=len(I)
        p=[-1]*(l*(rl+cl))
        multiplier=1
        for k,v in enumerate(pi):
            i,j,a=I[k],J[v],alpha[k]
            L,u,g=row.matches[a,j]
            R,w,f=col.matches[a,i]
            multiplier*=g*f
            for x,y in L:p[k*rl+x]=k*rr+y
            for x,y in R:p[l*rl+v*cl+x]=l*rr+v*cr+y
            p[k*rl+u]=l*rr+v*cr+w
        return parity(p)*multiplier*parity(pi)
    rng=Random(8601)
    cases=0
    ext={row.matches[a,j][2]*col.matches[a,i][2] for i,j,a in product(range(h),range(h),A)}
    assert ext=={-1,1}
    for l in (1,2,3,5,9,16,h-1,h):
        I=sorted(rng.sample(range(h),l))
        J=sorted(rng.sample(range(h),l))
        if l<=3:
            inputs=product(permutations(range(l)),product(A,repeat=l))
            # product() materializes the two finite factors only.
        else:
            inputs=((rng.sample(range(l),l),rng.choices(A,k=l)) for _ in range(15))
        sig=set()
        for p,a in inputs:
            sig.add(full_sign(I,J,p,a))
            cases+=1
        assert len(sig)==1
    print("permutation signs",cases)
    return n,e


if __name__=="__main__":
    test()
    test(26)

