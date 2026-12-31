"""Construct the actual parameter graphs, verify connectivity/allowed edges,
path counts, root transforms and two boundary attacks. Python standard library."""
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without -O')
ROOT=Path(__file__).resolve().parent


def gadget(N):
    # Vertices are created in reverse topological order starting with sink 0.
    arcs=[[]]
    root=0
    for bit in bin(N)[3:]:
        a=len(arcs)
        arcs.extend([[root],[root],[a,a+1]+([0] if bit=='1' else [])])
        root=a+2
    assert root and all(len(A)==len(set(A)) for A in arcs)
    ways=[1]
    for i in range(1,len(arcs)):
        assert all(j<i for j in arcs[i])
        ways.append(sum(ways[j] for j in arcs[i]))
    reach={root}
    for i in reversed(range(len(arcs))):
        assert i in reach
        reach.update(arcs[i])
    assert ways[-1]==N
    return arcs


class Builder:
    def __init__(self,m,s):
        self.side=[0]*m+[1]*m
        self.edges={}
        for i in range(m):
            for d in (0,2,1,s):
                self.link(i,m+(i+d)%m,d%2)

    def vertex(self,side):
        self.side.append(side)
        return len(self.side)-1

    def link(self,u,v,c=0):
        assert self.side[u]!=self.side[v]
        if self.side[u]:
            u,v=v,u
        assert (u,v) not in self.edges
        self.edges[u,v]=c

    def B(self,arcs,side):
        if arcs is None:
            x,y=self.vertex(side),self.vertex(1-side)
            a,b=self.vertex(1-side),self.vertex(side)
            self.link(x,y,1)
            self.link(x,a)
            self.link(a,b)
            self.link(b,y)
            return x,y
        n=len(arcs)
        out=[None]+[self.vertex(side) for i in range(1,n)]
        entry=[self.vertex(1-side) for j in range(n-1)]+[None]
        for i,A in enumerate(arcs):
            for j in A:
                self.link(out[i],entry[j])
            if 0<i<n-1:
                self.link(out[i],entry[i])
        return out[-1],entry[0]

    def chain(self,u,v,k,arcs):
        assert self.edges.pop((u,v))==0
        a=u
        for _ in range(k):
            x,y=self.B(arcs,1)
            j,p=self.B(arcs,0)
            mid=self.vertex(1)
            tail=self.vertex(0)
            for b,c in [(a,x),(y,mid),(j,mid),(p,tail)]:
                self.link(b,c)
            a=tail
        self.link(a,v)

    def paths(self,L):
        for (u,v),c in list(self.edges.items()):
            if not c:
                continue
            self.edges.pop((u,v))
            old=u
            for i in range(1,2*L):
                new=v if i==2*L-1 else self.vertex(i%2)
                self.link(old,new,i%2)
                old=new

    def check(self):
        # Find an actual perfect matching by augmenting paths. Then contract
        # matched edges, orient nonmatching edges left to right and check SCC.
        left=[i for i,s in enumerate(self.side) if not s]
        assert len(left)*2==len(self.side)
        adj={u:[] for u in left}
        for u,v in self.edges:
            adj[u].append(v)
        f={}
        g={}
        for start in left:
            Q=[start]
            trace={}
            end=None
            for u in Q:
                for v in adj[u]:
                    if v in trace:
                        continue
                    trace[v]=u
                    if v not in g:
                        end=v
                        break
                    Q.append(g[v])
                if end is not None:
                    break
            assert end is not None
            while end is not None:
                u=trace[end]
                old=f.get(u)
                f[u],g[end]=end,u
                end=old
        assert len(g)==len(left) and all((i,f[i]) in self.edges and g[f[i]]==i for i in left)
        direct={u:[] for u in left}
        reverse={u:[] for u in left}
        for u,v in self.edges:
            direct[u].append(g[v])
            reverse[g[v]].append(u)
        for links in (direct,reverse):
            reach={left[0]}
            Q=[left[0]]
            for u in Q:
                for v in links[u]:
                    if v not in reach:
                        reach.add(v)
                        Q.append(v)
            assert len(reach)==len(left)
        return len(self.side),len(self.edges),sum(self.edges.values())


def truth(m,s):
    # Inclusion-exclusion at a radix strictly above the largest coefficient.
    r=4**m+1
    mask=(1<<m)-1
    pop=bytearray(bin(i).count('1') for i in range(mask+1))
    rows=[((1<<i)|(1<<((i+2)%m)),(1<<((i+1)%m))|(1<<((i+s)%m))) for i in range(m)]
    total=0
    for S,q in enumerate(pop):
        z=(-1)**(m-q)
        for blue,red in rows:
            z*=pop[S&blue]+r*pop[S&red]
            if not z:
                break
        total+=z
    out=[]
    for i in range(m+1):
        total,a=divmod(total,r)
        out.append(a)
    assert total==0 and sum(out)<r and all(bool(c)==(t%2==0) for t,c in enumerate(out))
    return out


def old_data(m):
    lines=(ROOT/('moment_missing.txt' if m==16 else 'moment_extra.txt')).read_text().splitlines()
    N=int(lines[0].split()[1])
    T=truth(m,5 if m==16 else 9)
    rows={(u,int(t)):int(c) for u,t,c in map(str.split,lines[1:])}
    z=[(N*T[t] if m==20 else 0)+rows.get(('-',t),0) for t in range(m+1)]
    if m==16:
        assert (T[8],z[8])==(7280,0)
    else:
        assert T[9]==0 and z[9]==10*N
    # Two blocks instead of five, deleting both endpoints of the first copy
    # in each block. The surviving polynomial is the old root minus its blue edge.
    j=6 if m==16 else 9
    num=rows['-',j]-rows['0,'+str(m),j]
    assert num%N
    print('m',m,'N',N,'d',N.bit_length()-1,'ones',bin(N).count('1'),
          'truth',T,'weak two-block residual',num,'over',N,flush=True)
    return N,T,z


def transform(Z,L,b,factor):
    Y=[0]*(L*(len(Z)-1)+b+1)
    for i,a in enumerate(Z):
        for j in range(b+1):
            Y[i*L+j]+=a*factor*comb(b,j)
    return Y


def family(m,k,N,T,z):
    L=k+5
    b=2*L-2
    d=N.bit_length()-1
    p=bin(N).count('1')
    s=5 if m==16 else 9
    G=Builder(m,s)
    G.chain(0,m,5,gadget(N))
    G.paths(L)
    G.chain(1,m+3,b,None)
    result=G.check()
    assert result==(2*m+60*d+10+(4*m+20)*(L-1),4*m*L+70*d+10*p+24*(L-1),2*m*L+2*b)
    actual=transform(T,L,b,N**5)
    pseudo=transform(z,L,b,N**4)
    off=8 if m==16 else 9
    target=(off+1)*L-1
    assert actual[target]==N**5*T[off]*comb(b,L-1)
    assert pseudo[target]==N**4*z[off]*comb(b,L-1)
    assert bool(actual[target])!=bool(pseudo[target])
    assert actual[:L]==pseudo[:L] and actual[-L:]==pseudo[-L:]
    assert [i for i,a in enumerate(actual) if not a]==[2*j*L-1 for j in range(1,m//2+1)]
    for q in range(1,k+1):
        for rem in range(q):
            x=[(i,c) for i,c in enumerate(actual) if c and i%q==rem]
            y=[(i,c) for i,c in enumerate(pseudo) if c and i%q==rem]
            assert x[0]==y[0] and x[-1]==y[-1]
    assert all(sum(actual[i::2])!=sum(pseudo[i::2]) for i in (0,1))
    if m==20:
        assert all(a==0 for a in actual[2*L-1::2*L])
        assert any(a>0 for a in pseudo[2*L-1::2*L])
        assert transform(T,L,b+1,N**5)[target]>0
    print('m k L',m,k,L,'vertices edges red',result,'target',target,'true/alt bits',
          actual[target].bit_length(),pseudo[target].bit_length(),flush=True)


if __name__=='__main__':
    for m in (16,20):
        D,T,Z=old_data(m)
        for k in (2,3,8,17):
            family(m,k,D,T,Z)
