"""Tree response sets over F2^2 for a rank-two interface. No graph-origin constraints."""
from functools import lru_cache
from collections import defaultdict,deque,Counter
from itertools import product
from ultra_check_40_tools import bits

def det(x,y):return int(x and y and x!=y)
def sym(p,q):return det(p&3,q&3)^det(p>>2,q>>2)
# Under an invertible change of the two colour coordinates, the external field has four forms.
fields=(1,4,5,9)
def put(A,k):return A<<(16*k)
def get(A,k):return (A>>(16*k))&65535
@lru_cache(16384)
def xor_sum(U,V):
    X=0
    for i in bits(U):
        for j in bits(V):X|=1<<(i^j)
    return X
masks=[sum(sym(p,q)<<q for q in range(16)) for p in fields]
def atom(t):
    return t, (1<<t)&14, sum(put(1<<((c if t&1 else 0)|(c<<2 if t&2 else 0)),3*j+c-1)
                             for j in range(4) for c in [1,2,3])
@lru_cache(16384)
def messages(H):
    result=[]
    for j,m in enumerate(masks):
        a,b,c=[get(H,j*3+i) for i in range(3)]
        for x,y,z in [(a,b,c),(b,c,a),(c,a,b)]:
            result.append((x&~m)|((y|z)&m))
    return tuple(result)
def merge(U,V):
    x,s,A=U;y,t,B=V
    return (x^y,14 if (s|t).bit_count()>=2 else s|t,
            sum(put(xor_sum(get(A,j),z),j) for j,z in enumerate(messages(B))))

def transform(p,x,y):
    def col(a):return (x if a&1 else 0)^(y if a&2 else 0)
    return col(p&3)|(col(p>>2)<<2)
def terminal(A):
    adj=set()
    for j,p in enumerate(fields):
        for c in range(3):
            for q in bits(get(A,3*j+c)):
                if not q or sym(p,q):continue
                for x,y in product(range(1,4),repeat=2):
                    if x!=y:adj.add((transform(p,x,y),transform(q,x,y)))
    return frozenset(adj)

def compress(A):
    # Keep one representative per orbit under invertible colour transformations.
    # Bit i*4+j marks a pair of external and response outputs.
    Y=0
    for j,p in enumerate(fields):
        V=get(A,j*3)|get(A,j*3+1)|get(A,j*3+2)
        for q in bits(V&~masks[j]&~1):Y|=1<<(16*j+q)
    return Y

def unpack(Y):
    R=set()
    for i in bits(Y):
        p,q=fields[i//16],i%16
        for x,y in product(range(1,4),repeat=2):
            if x!=y:R.add((transform(p,x,y),transform(q,x,y)))
    return R

def search():
    import random
    R=random.Random(4090)
    reps={}
    def check(X,tag):
        h,s,A=X
        assert h==0
        if s!=14:return False
        r=compress(A)
        if r not in reps:reps[r]=tag
        return True
    def paths(seq,X,total,n):
        if len(seq)==n-1:
            return int(bool(total) and check(merge(atom(total),X),tuple(seq+[total])))
        return sum(paths(seq+[i],merge(atom(i),X),total^i,n) for i in range(4))
    for n in range(3,10):
        num=sum(paths([i],atom(i),i,n) for i in (1,2,3))
        print('path',n,num,len(reps),flush=True)
    for _ in range(5000):
        n=R.randint(5,100)
        prev=[R.randrange(i) for i in range(1,n)]
        t=[R.randrange(4) for i in range(n-1)]
        x=0
        for y in t:x^=y
        t.append(x)
        H=[atom(i) for i in t]
        for k in range(n-1,0,-1):
            j=prev[k-1]
            H[j]=merge(H[j],H[k])
        check(H[0],(prev,t))
    minimal=[]
    for y in sorted(reps,key=int.bit_count):
        if not any(z&y==z for z in minimal):minimal.append(y)
    print('distinct responses/minimal',len(reps),len(minimal),flush=True)
    X={z:unpack(z) for z in minimal}
    m=1<<20
    for i,A in X.items():
        for j,B in X.items():
            n=sum((q,p) in B for p,q in A)
            if not n:print('gap',reps[i],reps[j],A,B);return
            m=min(m,n)
    print('all compatible, min',m)
if __name__=='__main__':search()
