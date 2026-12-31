from signed_partition import obstr,pc,alt,bits
from check_partition import pairing,Counter

def line_solve(M,P,maybe=False):
    n=len(M)
    A=[(1<<a)|(1<<b) for a,b in M];F=(1<<n)-1
    good=[]
    for s in range(1,F+1):
        H=sum(A[i] for i in bits(s))
        if not (H&-H)&P or not alt(H,P):continue
        good.append(s)
    B={0:[]}
    for s in good:
        for r in list(B):
            if not s&r and s|r not in B:B[s|r]=B[r]+[s]
    if maybe:return B.get(F),good
    return F in B
def P0(n):return 1+sum(1<<i for i in range(1,2*n-2,2))
if __name__=='__main__':
    for n in range(2,8):
        C=Counter();p=P0(n)
        for M in pairing(list(range(2*n))):
            if obstr(M,p):
                C['K fails']+=1
                continue
            g,S=line_solve(M,p,True)
            if g is None:
                C['hole']+=1
                if C['hole']==1: print(n,'hole',M,S,flush=True)
            else:C[len(g)]+=1
        print(n,C,flush=True)
