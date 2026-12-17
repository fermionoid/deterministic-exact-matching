"""Two exceptional rows in an otherwise full shifted Vandermonde."""
from itertools import combinations
from random import Random

def trial(n,A,a,b,p=1000000007,t=31239,allow_single=True):
    # values of polynomial with n-2 required roots
    H=[1]
    for i in A:
        z=t+i
        H=[(x-z*y)%p for x,y in zip([0]+H,H+[0])]
    H=[0]+H+[0]
    def vals(u):
        X=[r*pow(t+u,j,p)%p for j,r in enumerate(H[1:])]
        Y=[r*pow(t+u,j,p)%p for j,r in enumerate(H[:-1])]
        x=y=mask=0
        for i in range(1,1<<n):
            d=i&-i
            j=d.bit_length()-1
            z=-1 if mask&d else 1
            x=(x+z*X[j])%p
            y=(y+z*Y[j])%p
            mask^=d
            if not allow_single and mask&(mask-1)==0:continue
            if x==0 and y==0:yield None,mask;continue
            yield (y*pow(x,-1,p))%p if x else -1,mask
    D={}
    for u,e in vals(a):
        if u is None:yield e,(1<<n)-1
        D.setdefault(u,[]).append(e)
    for u,f in vals(b):
        if u is None:yield (1<<n)-1,f
        for e in D.get(u,[]):
            if (e|f)&(e|f)-1:yield e,f
def verify(n,A,a,b,e,f):
    for t in range(1,2*n+2):
        H=[1]
        for i in A:
            H=[x-(t+i)*y for x,y in zip([0]+H,H+[0])]
        H=[0]+H+[0]
        def z(u,S):
            return [sum((t+u)**j*H[j+s] for j in range(n) if S>>j&1) for s in range(2)]
        X,Y=z(a,e);L,R=z(b,f)
        if X*R!=Y*L:return False
    return True
if __name__=="__main__":
    for n in range(3,16):
        for a,b in combinations(range(n),2):
            if a+b>n-1:continue
            A=tuple(i for i in range(n) if i not in (a,b))
            for e,f in trial(n,A,a,b):
                if verify(n,A,a,b,e,f):
                    print(n,A,a,b,bin(e),bin(f),flush=True)
                    raise SystemExit
        print('finished',n,flush=True)
