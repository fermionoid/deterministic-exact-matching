"""Compare exact cycle packing sizes and time-expanded controllability relaxations."""
from itertools import permutations
from collections import Counter
import random,sys

def profile(p):
    # p[i] = rank of i in order giving a second directed path after rotation
    n=len(p)
    q=[None]*n
    for a,b in zip(p,p[1:]):
        q[a]=b
    # D default i -> i+1, additional i -> q[i]+1
    W=[[(x+1)%n for x in (i,q[i]) if x is not None] for i in range(n)]
    return W

def packings(W):
    n=len(W)
    out=set()
    def visit(i,cols,k):
        if i==n:
            out.add(k)
            return
        if not (cols>>i&1):
            visit(i+1,cols|1<<i,k)
        for j in W[i]:
            if not(cols>>j&1):visit(i+1,cols|1<<j,k+1)
    visit(0,0,0)
    return out

def reverse(W):
    return [[i for i,row in enumerate(W) if j in row] for j in range(len(W))]

def lifted_match(W,v,k,paths=False):
    # launching at time 0 through n except k, source always v.
    # minors of [I,zA] or convolution might reverse v.
    n=len(W)
    Q=n*n
    starts={i*n+v for i in range(n+1) if i!=k}
    row=[[i]+[(i//n+1)*n+j for j in W[i%n]] for i in range(Q)]
    pred={}
    def inc(i):
        for j in row[i]:
            if j in starts or j in seen:continue
            seen.add(j)
            if j not in pred or inc(pred[j]):
                pred[j]=i
                return True
        return False
    for i in range(Q):
        seen=set()
        if not inc(i):return False
    if not paths:return True
    out=[]
    nxt={i:j for j,i in pred.items()}
    for i in sorted(starts):
        path=[i%n]
        while i<Q:
            i=nxt[i]
            path.append(i%n)
        out.append(path)
    return out

def clear(W,k):
    for T in (W,reverse(W)):
        for v in range(len(W)):
            if not lifted_match(T,v,k):return False
    return True

def run(upper):
    for n in range(3,upper+1):
        st=Counter()
        for suffix in permutations(range(1,n)):
            p=(0,)+suffix
            W=profile(p)
            if any(i in row for i,row in enumerate(W)):continue
            actual=packings(W)
            st['graph']+=1
            for k in set(range(n+1))-actual:
                if k==1:continue
                st['no']+=1
                if not clear(W,k):
                    st['detected']+=1
                    continue
                st['miss']+=1
                if st['miss']<4:print(n,p,W,k,sorted(actual),flush=True)
        print(n,st,flush=True)

if __name__=='__main__':run(int(sys.argv[1]))
