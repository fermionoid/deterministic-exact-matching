"""Checks on hidden chains, adversarial labels and a small CRT table."""
from itertools import combinations,product,permutations
from math import comb,prod
from random import Random
from hidden import probe,values,integer_assignment
from blind import _sign,_det

PI=2**61-1
P=1000003


class Board:
    """Chain generator. The numerical solver receives only the final edges."""
    def __init__(self,h):
        self.left=list(range(h))
        self.right=list(range(h,2*h))
        self.edges=[]
        self.paths=[]

    def add(self,u,v,c,q):
        pos=len(self.edges)
        for stage in range(q):
            last=stage+1==q
            b=v if last else self.fresh(False)
            a=[self.fresh(True) for i in range(3)]
            d=[self.fresh(False) for i in range(3)]
            for s in (0,1):
                self.edges.extend((a[j],d[(j+s)%3],0) for j in range(3))
            self.edges.extend([(a[0],b,c if stage==0 else 0),(u,d[0],0),(u,d[2],0)])
            if not last:
                u=self.fresh(True)
                self.edges.append((u,b,0))
        self.paths.append((pos,q))

    def fresh(self,left):
        i=len(self.left)+len(self.right)
        (self.left if left else self.right).append(i)
        return i

    def shuffle(self,seed):
        rng=Random(seed)
        n=len(self.left)+len(self.right)
        perm=list(range(n))
        rng.shuffle(perm)
        es=[(perm[u],perm[v],c) for u,v,c in self.edges]
        shuffled=[(u,v,c) if rng.randrange(2) else (v,u,c) for u,v,c in es]
        rng.shuffle(shuffled)
        def parity(side):
            a=[perm[i] for i in side]
            return _sign(sorted(range(len(side)),key=a.__getitem__))
        return n,es,shuffled,parity(self.left)*parity(self.right)


def switches(a):
    g=Board(2*a)
    for i,j,k in product(range(a),range(2),range(2)):
        g.add(2*i+j,2*a+2*i+k,0,a)
    for i,j in product(range(a),repeat=2):
        if i!=j:g.add(2*i,2*a+2*j,1,1)
    return g


def contracted(g,weights,a,p):
    """Sum both states directly. No divisions by local inactive weights."""
    pair=[]
    for pos,q in g.paths:
        on,off=-1,1
        for i in range(q):
            s=pos+10*i
            d,e,f,u,v,w,m,l,r=weights[s:s+9]
            off=off*(d*e*f+u*v*w)%p
            on=on*m*e*(l*f-r*w)%p
            if i<q-1:off=off*weights[s+9]%p
        pair.append((off,on))
    idle=[]
    live=[]
    for i in range(a):
        b=pair[4*i:4*i+4]
        pos=prod(b[j][int(j in (0,3))] for j in range(4))
        neg=prod(b[j][int(j in (1,2))] for j in range(4))
        idle.append((pos-neg)%p)
        live.append(prod(b[j][int(j==3)] for j in range(4))%p)
    red={}
    for i,j in product(range(a),repeat=2):
        if i!=j:
            red[i,j]=pair[4*a+len(red)]
    nonzero=prod(b for b,_ in red.values() if b)%p
    zeros={ij for ij,(b,_) in red.items() if not b}
    ans=0
    for i,j in combinations(range(a),2):
        if zeros-{(i,j),(j,i)}:
            continue
        value=-nonzero
        for key in [(i,j),(j,i)]:
            b,d=red[key]
            value=value*d*pow(b or 1,-1,p)%p
        for k in range(a):
            value=value*(live[k] if k in (i,j) else idle[k])%p
        ans=(ans+value)%p
    return ans


def large(a,seed,target):
    assert a>=4 and target in (1,2)
    g=switches(a)
    n,es,shuffled,parity=g.shuffle(seed)
    assert n==38*a*a-10*a and len(es)==49*a*a-13*a
    assert PI>n**3
    got=probe(n,shuffled,target,PI,7,P)
    expected=0
    if target==2:
        expected=parity*contracted(g,values(n,es,PI,7,P,2,1),a,P)%P
    assert expected==got['residue'],(expected,got)
    return dict(n=n,m=len(es),core=comb(a,2)*2**(a-2) if target==2 else 0,
                log2_per_core=5*a*a-a,**got)


def adversarial():
    """An eight-cycle with one new switch per edge and ordered filler pairs."""
    rows=[9,6,5,8]
    cols=[1,2,4,3]
    pairs=[(rows[i],cols[(i+j)%4]) for j in (0,1) for i in range(4)]
    # Number vertices from 1 here. Each group uses an interval of ten labels.
    left=rows[:]
    right=cols[:]
    es=[]
    family=sorted({a+b for a,b in pairs})
    for a,b in pairs:
        start=family.index(a+b)
        x=[a+10*(1+3*start+i) for i in range(3)]
        y=[b+10*(1+3*start+i) for i in range(3)]
        left.extend(x)
        right.extend(y)
        for d in (0,1):
            es.extend((x[i],y[(i+d)%3]) for i in range(3))
        es.extend([(x[0],b),(a,y[0]),(a,y[2])])
    n=10*(1+3*len(family))
    assert len(set(left+right))==len(left)+len(right)
    rest=sorted(set(range(1,n+1))-set(left+right))
    left+=rest[::2]
    right+=rest[1::2]
    es+=list(zip(rest[::2],rest[1::2]))
    raw=[(u-1,v-1,0) for u,v in es]
    row={v:i for i,v in enumerate(left)}
    col={v:i for i,v in enumerate(right)}
    rng=Random(8244)
    for _ in range(36):
        f=[rng.randrange(P) for i in range(2*n+1)]
        positions=[(row[u],col[v],0,f[u+v]) for u,v in es]
        assert _det(n//2,positions,1,P)==0
    out=probe(n,raw,0,PI,7,P)
    assert out['residue']
    return dict(n=n,m=len(es),trials=36,**out)


def crt(n):
    """Use exact integers on each permutation of disjoint blue squares."""
    assert n in (4,8)
    z,a=integer_assignment(n,n//4,bit_cap=5000000)
    # This signed form is killed by consecutive unperturbed exponents.
    assert a[0]*a[3]!=a[1]*a[2]
    assert z>max(a)**n
    # Every choice of two rows and two columns must be nonsingular.
    tests=0
    for i,j,k,l in permutations(range(n),4):
        if i>j or k>l:continue
        assert a[i]!=a[j] and a[k]!=a[l] and z
        if tests<2 or n==4:
            val=(1+z*a[i]*a[k])*(1+z*a[j]*a[l])-(1+z*a[i]*a[l])*(1+z*a[j]*a[k])
            assert val==z*(a[i]-a[j])*(a[k]-a[l]) and val
        tests+=1
    return dict(n=n,tests=tests,max_bits=max(x.bit_length() for x in a))


def seed_field():
    state=4
    for i in range(59):state=(state*state-2)%PI
    assert state==0
    return dict(exponent=61,lucas_lehmer=state)


def run(kind,x=0,y=0,z=0):
    if kind=='block':return large(x,y,z)
    if kind=='sums':return adversarial()
    if kind=='crt':return crt(x)
    if kind=='field':return seed_field()
    raise ValueError(kind)


if __name__=='__main__':
    import sys,json
    print(json.dumps(run(sys.argv[1],*map(int,sys.argv[2:]))))
