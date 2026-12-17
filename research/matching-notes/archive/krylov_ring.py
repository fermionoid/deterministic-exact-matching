from krylov_subdivision import expand
from krylov_hull import *
from itertools import product
def candidate(m,d,w):
    A=[(i,(i+1-d)%m) for i in range(m)]
    W,B=expand(None,A,w)
    n=len(W)
    S=sizes(W)
    return n,B,W,S
def run(maxt,mode):
    st=Counter()
    for n in range(5,maxt+1):
        for m in range(4,min(10,n)+1):
            for ds in product(range(1,4),repeat=m):
                if sum(ds)!=n or any(ds>ds[i:]+ds[:i] for i in range(m)):continue
                if mode==0 and (n%2 or m%2):continue
                for d in range(2,m):
                    nn,B,W,S=candidate(m,d,ds)
                    C=[n//2] if mode==0 else sorted(set(range(min(S-{0})+1,n))-S)
                    for k in C:
                        if k in S or not clear(W,k): continue
                        st[m]+=1
                        if feasible(n,B,k):
                            print('found',n,m,d,ds,B,k,S,flush=True)
                            feasible(n,B,k,True);return
        print(n,st,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
