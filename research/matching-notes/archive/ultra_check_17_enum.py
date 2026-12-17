"""Direct enumeration of matchings and descending moves in the two graphs.
Only the standard library. Number all left vertices first, then all right ones.
"""
from collections import Counter,defaultdict
from math import prod


def core(k):
    return [v+str(i) for i in range(1,k+1) for v in 'XYZ']+['B'+str(j) for j in range(k+1)]


def graph(k,added,aux=True):
    assert k>=2
    D=core(k)
    C=['C'+str(i) for i in range(k+3)] if aux else []
    left=C+D
    right=left+(['h'] if aux else [])
    E=[(v,v,0) for v in D]
    E.extend((v,w,int(v.startswith('B'))) for v,w in zip(D,D[1:]+D[:1]))
    E.extend(('B0','B'+str(k+1-s),0) for s in range(1,k))
    if aux:
        E.extend((v,v,0) for v in C)
        E.extend((v,'h',int(i==1)) for i,v in enumerate(C))
        E.extend((C[i],C[i-1],int(i>=2)) for i in range(1,len(C)))
        for v in D:
            i=int(v[1:])
            t={'X':i+1,'Y':i+1,'Z':i+2,'B':k+2-i}[v[0]]
            E.append((v,C[t],0))
            if v.startswith('Z'):
                E.append((v,C[t-1],1))
    if added:
        E.extend(('Z'+str(i),w+str(i),1) for i in range(1,k+1) for w in 'XY')
    assert len(E)==(17*k+10 if aux else 9*k+1)+2*k*int(added)
    assert len({(u,v) for u,v,c in E})==len(E)
    return left,right,E


def matchings(L,R,E):
    """Rows are processed in order. No cost bounds or structural classification."""
    ids={v:i for i,v in enumerate(R)}
    adj=[[] for _ in L]
    for j,(u,v,w) in enumerate(E):
        adj[L.index(u)].append((j,1<<ids[v],w))
    n=len(L)
    end=(1<<len(R))-1
    allowed=len(R)-n
    last=[end]*(n+1)
    for i in reversed(range(n)):
        last[i]=last[i+1]
        for e,b,c in adj[i]:
            last[i]&=~b
    M=[]
    def visit(i,used,sign,cost):
        stuck=last[i]&~used
        if stuck and (not allowed or stuck&(stuck-1)):
            return
        if i==n:
            hole=(end^used).bit_length()-1
            if hole>=0:
                sign*=(-1)**(n+hole)
            yield (R[hole] if hole>=0 else None,cost,sign,tuple(M))
            return
        for e,b,c in adj[i]:
            if used&b:
                continue
            # Inversions between this right endpoint and earlier ones.
            neg=bin(used&-b).count('1')&1
            M.append(e)
            yield from visit(i+1,used|b,-sign if neg else sign,cost+c)
            M.pop()
    yield from visit(0,0,(-1)**(n*(n-1)//2),0)


def expected(k,added):
    m=k+1
    S=set(range(m+1))
    if not added:
        S.remove(k)
    holes={'h':S,'C0':S}
    steps={'C1':S}
    for i in range(1,k+3):
        holes['C'+str(i)]=set(range(m+i+1))
        if i>=2:
            steps['C'+str(i)]=set(range(m+i))
    for v in core(k):
        i=int(v[1:])
        d=i+1
        if v=='X1':
            d=1
        if v[0]=='B':
            d=k+2-i
        holes[v]=set(range(m+d+1))
    for i in range(1,k+1):
        steps['Z'+str(i)]=set(range(m+i+2))
    for j in range(k+1):
        neighbor='B'+str(j+1) if j<k else 'X1'
        steps['B'+str(j)]=holes[neighbor]
    return {('f',v,t) for v,row in holes.items() for t in row}|{
        ('q',v,t) for v,row in steps.items() for t in row}


def hidden(k):
    return {('f','h',k),('f','C0',k),('q','C1',k)}


class Graph:
    def __init__(self,k,added):
        self.k=k
        self.L,self.R,self.E=graph(k,added)
        self.ids={(u,v):i for i,(u,v,c) in enumerate(self.E)}
        assert len(self.L)+len(self.R)==10*k+9
        self.red=defaultdict(list)
        for e,(u,v,c) in enumerate(self.E):
            if c:
                self.red[v].append((u,self.L.index(u),e))

    def enumerate(self,x=None,keep_hidden=False):
        """q counts red insertions at a formerly blue left vertex, i.e. reversed moves."""
        cnt=Counter()
        signed=Counter()
        special=defaultdict(list)
        target=hidden(self.k)
        for v,t,sign,M in matchings(self.L,self.R,self.E):
            key=('f',v,t)
            cnt[key]+=1
            if x is not None:
                value=sign*prod(x[e] for e in M)
                signed[key]+=value
            if keep_hidden and key in target:
                special[key].append((sign,M))
            for u,pos,e in self.red[v]:
                if self.E[M[pos]][2]:
                    continue
                q=('q',u,t)
                cnt[q]+=1
                if x is not None:
                    signed[q]-=value*x[e]
                if keep_hidden and q in target:
                    special[q].append((-sign,M+(e,)))
        if x is not None:
            assert all(signed['q',u,t]==-sum(x[e]*signed['f',v,t]
                       for e,(a,v,c) in enumerate(self.E) if a==u and c)
                       for u in self.L for t in range(len(self.L)+1))
        return cnt,signed,special

    def assignment(self,seed=0):
        k=self.k
        # Edge number j (zero based) gives 1+((j+seed) mod 101) on the old edges.
        x=[1+(j+seed)%101 for j in range(len(self.E))]
        for i in range(1,k+1):
            a,b,c='X'+str(i),'Y'+str(i),'Z'+str(i)
            if (c,a) in self.ids:
                for v in (a,b):
                    x[self.ids[c,v]]=(i+2)*x[self.ids[a,v]]
        return x


def check_core(k,added):
    L,R,E=graph(k,added,False)
    cnt=Counter()
    seen=set()
    for v,t,sign,M in matchings(L,R,E):
        assert v is None
        cnt[t]+=1
        seen.update(M)
    assert seen==set(range(len(E)))
    from math import comb
    targets={i:1 for i in list(range(k))+[k+1]}
    if added:
        for i in range(1,k+1):
            targets[i]=targets.get(i,0)+comb(k,i)*2**i
    assert dict(cnt)==targets
    return sum(cnt.values())


def main():
    for k in range(2,8):
        for added in (False,True):
            G=Graph(k,added)
            ncore=check_core(k,added)
            cnt,signed,_=G.enumerate(G.assignment())
            assert set(cnt)==expected(k,added),set(cnt)^expected(k,added)
            assert all(('f',v,0) in cnt for v in G.R)
            assert all(cnt[key]==(2**k if added else 0) for key in hidden(k))
            assert all(signed[key]==0 for key in hidden(k))
            levels=sum(1 for key in cnt if key[0]=='f')
            print('k',k,'H' if added else 'H0','core',ncore,
                  'near',sum(a for key,a in cnt.items() if key[0]=='f'),
                  'moves',sum(a for key,a in cnt.items() if key[0]=='q'),
                  'supports',levels,len(cnt)-levels,
                  'visible',sum(bool(t) for t in signed.values()),flush=True)


if __name__=='__main__':
    main()
