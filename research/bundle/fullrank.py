"""Full-rank masking reduction for an exact red target. See fullrank.md.

Use Instance(n, edges, r) for n even, n>=4. With bipartite=True place
the two equal shores first and second. All edge IDs are physical.
With adjacent=True, make the only two visible counts T-1 and T+1.
The public witness maps always take and return original input edge IDs.
"""
from itertools import combinations,product
from palette import _input


def _verify(n,es,r,ids):
    if (any(not 0<=e<len(es) for e in ids)
        or sorted(v for e in ids for v in es[e][:2])!=list(range(n))
        or sum(es[e][2] for e in ids)!=r):
        raise ValueError('not an exact perfect matching')


def charge(h,k1,k2,r1,r2):
    return 6*h*(2*k1+3*(h-k2))+2*r1+3*r2


def wanted(h,r,copy,j,c):
    return (h,j,r,c) if copy==0 else (j,h,c,r)


class Instance:
    def __init__(self,n,edges,r,bipartite=False,*,adjacent=False):
        if n<4 or n%2 or not 0<=r<=n//2:
            raise ValueError('n must be even >= 4, with target in range')
        self.original_n=n
        self.original_es=_input(n,edges)
        self.adjacent=adjacent
        if bipartite and any(not u<n//2<=v for u,v,_ in self.original_es):
            raise ValueError('incorrect shores')
        if adjacent:
            # A mandatory blue edge is the last edge in the augmented input.
            # Only the active copy can use it at the requested count.
            anchor=n//2 if bipartite else n
            edges=[(u,v+int(bipartite),c) for u,v,c in self.original_es]
            edges.append((anchor,n+1,0))
            n+=2
        else:
            edges=self.original_es
        h=n//2
        B=6*h
        self.n,self.h,self.r,self.target = n,h,r,B*B
        self.es=_input(n,edges)
        self.bipartite=bipartite
        scale=3 if adjacent else 1
        if adjacent:
            qA=3*(2*h*B+2*r)-1
            qB=3*(3*h*B-3*r)-1
            self.dormant=9*h*B+qA
            self.target=self.dormant+6*B+10
        self.edges=[]
        self.paths={}
        self.next_vertex=6*n+2
        self.shore=[(v>=h)^(i==2) for c in range(2) for v in range(n) for i in range(3)]
        self.shore.extend([False,True])
        self.idle=[(0,0)]+[(1,w) for w in sorted({e[2] for e in self.original_es})]
        self.dummy=list(product(range(h),range(h,n)) if bipartite else combinations(range(n),2))
        if bipartite:
            self.dummy.extend((i,i+h) for i in range(h))
        self.sites=[]
        for j in range(2):
            a=3*n*j
            for u in range(n):
                b=a+3*u
                # R, D, G in this order. The Boolean records use of R.
                use=scale*B if j==0 else 0
                skip=0 if j==0 else scale*3*B//2
                if adjacent and u==anchor:
                    if j==0: skip+=qA
                    else: use+=qB
                self._path(('gate',j,u,True),b+1,b+2,use)
                self._path(('gate',j,u,False),b,b+2,skip)
            for i,(u,v,w) in enumerate(self.es):
                for tag in [0,1]:
                    self._path(('real',j,i,tag),a+3*u,a+3*v,scale*(2+j)*w,flip=bool(tag))
            for i,(u,v) in enumerate(self.dummy):
                self._path(('dummy',j,i),a+3*u+1,a+3*v+1,0)
            self.sites.append(self.paths['dummy',j,0][1])

        for j in range(2):
            for k,c in self.idle:
                val=self.target-scale*charge(h,*wanted(h,r,j,k,c))
                if adjacent and j==1: val-=qA+qB
                assert val>=3
                for alt in range(self.variants(j,k)):
                    self._path(('select',j,k,c,alt),6*n,6*n+1,val,flip=bool(alt))

        # Each splice adds two cross connections, one with a cancelling
        # three-edge alternative. The components before splicing have even order.
        self.bridges=[]
        fixed=self.paths['select',0,0,0,0]
        for j in range(2):
            e,f=self.sites[j],fixed[1+2*j]
            u,v,_=self.edges[e]
            x,y,_=self.edges[f]
            if bipartite and self.shore[u]==self.shore[x]:
                x,y=y,x
            a=self._edge(u,x,0)
            b=self._edge(v,y,0)
            self._path(('splice',j),v,y,0)
            self.bridges.append((e,f,a,b))
        self.order=self.next_vertex
        if adjacent and bipartite:
            # Put the actual shores first and second so every initial
            # multiplier in the bipartite determinant is positive.
            order=sorted(range(self.order),key=self.shore.__getitem__)
            pos={u:i for i,u in enumerate(order)}
            self.edges=[(min(pos[u],pos[v]),max(pos[u],pos[v]),c) for u,v,c in self.edges]
            self.shore=[self.shore[i] for i in order]

    def variants(self,j,k):
        return 1 if (j==0 or self.adjacent) and k==0 else 2

    def _edge(self,u,v,c):
        if self.bipartite and self.shore[u]==self.shore[v]:
            raise ArithmeticError('not bipartite')
        self.edges.append((min(u,v),max(u,v),int(c)))
        return len(self.edges)-1

    def _path(self,key,u,v,cost,flip=False):
        # Used odd-numbered segments have the requested total. All
        # even-numbered segments are blue. Swap one consecutive pair of
        # private vertex labels to reverse the relative sign at the centre.
        if u>v:
            u,v=v,u
        by_length=self.bipartite and self.adjacent and flip
        d=max(1,cost-1)+int(by_length)
        interior=list(range(self.next_vertex,self.next_vertex+2*d))
        self.next_vertex+=2*d
        if flip and not by_length:
            interior[0],interior[1]=interior[1],interior[0]
        self.shore.extend([False]*(2*d))
        for i,x in enumerate(interior):
            self.shore[x]=self.shore[u]^(i%2==0)
        seq=[u]+interior+[v]
        self.paths[key]=[self._edge(a,b,i%2==0 and i//2<cost)
                         for i,(a,b) in enumerate(zip(seq,seq[1:]))]

    def project(self,ids):
        """Check the entire physical matching and return the active original IDs."""
        ids=set(ids)
        _verify(self.order,self.edges,self.target,ids)
        mode=[k for k,s in self.paths.items() if k[0]=='select' and s[0] in ids]
        if len(mode)!=1:
            raise ArithmeticError('selection')
        j=mode[0][1]
        old=sorted(k[2] for k,s in self.paths.items() if k[:2]==('real',j) and s[0] in ids)
        _verify(self.n,self.es,self.r,old)
        if self.adjacent:
            if old.pop()!=len(self.original_es):
                raise ArithmeticError('missing anchor')
            _verify(self.original_n,self.original_es,self.r,old)
        return old

    def witness(self,old,copy=0,free=None,forced_dummy=None,tag=0,alt=0,splice=None):
        """free is either None or the ID of the single idle real edge."""
        orig=list(old)
        _verify(self.original_n,self.original_es,self.r,orig)
        old=orig+[len(self.original_es)] if self.adjacent else orig
        if free is not None and not 0<=free<len(self.original_es):
            raise ValueError('invalid idle edge ID')
        idle=[] if free is None else [free]
        k,c=len(idle),sum(self.es[i][2] for i in idle)
        if not 0<=alt<self.variants(copy,k):
            raise ValueError('invalid selector variant')
        active={('select',copy,k,c,alt)}
        for j in range(2):
            real=old if j==copy else idle
            active.update(('real',j,i,tag) for i in real)
            used={v for e in real for v in self.es[e][:2]}
            active.update(('gate',j,v,v in used) for v in range(self.n))
            left=set(range(self.n))-used
            if j!=copy and forced_dummy is not None:
                a,b=self.dummy[forced_dummy]
                left.remove(a)
                left.remove(b)
                active.add(('dummy',j,forced_dummy))
            if self.bipartite:
                pairs=zip(sorted(x for x in left if x<self.h),
                          sorted(x for x in left if x>=self.h))
            else:
                t=sorted(left)
                pairs=zip(t[::2],t[1::2])
            for a,b in pairs:
                active.add(('dummy',j,self.dummy.index((a,b))))
        chosen={e for key,path in self.paths.items()
                for e in path[0 if key in active else 1::2]}
        if splice is not None:
            j,via=splice
            e,f,a,b=self.bridges[j]
            chosen.remove(e)
            chosen.remove(f)
            chosen.add(a)
            if via:
                p=self.paths['splice',j]
                chosen.remove(p[1])
                chosen.update(p[::2])
            else:
                chosen.add(b)
        result=sorted(chosen)
        if self.project(result)!=sorted(orig):
            raise ArithmeticError('round trip')
        return result

    def cover(self,old):
        """A polynomial family of actual witnesses using all target edges."""
        for j in (0,1):
            for e in [None]+list(range(len(self.original_es))):
                for tag,alt in product(range(2),range(self.variants(j,int(e is not None)))):
                    yield self.witness(old,j,e,tag=tag,alt=alt)
            for i in range(len(self.dummy)):
                yield self.witness(old,j,forced_dummy=i)
            for via in (False,True):
                # Idle uses a real edge so the designated selector path is unused.
                yield self.witness(old,j,old[0],splice=(j,via))


def amplify(n,es,k):
    """Raise connectivity using k ports and k-1 guards per vertex.

    The sum of signed cofactors of the internal matrix is one.
    """
    if k<4:
        raise ValueError('k >= 4 required')
    es=_input(n,es)
    b=2*k-1
    out=[]
    for v in range(n):
        for i in range(k-1):
            for j in range(k):
                if i!=j:
                    out.append((b*v+j,b*v+k+i,0))
    offset=len(out)
    for u,v,c in es:
        out.extend((b*u+i,b*v+j,c) for i in range(k) for j in range(k))
    return b*n,out,offset
