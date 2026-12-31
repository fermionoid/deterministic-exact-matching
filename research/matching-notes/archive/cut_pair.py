from side_pair import pm,product,ids,Counter
from itertools import permutations
from cycle_span import pc,bits

def supports(k=3):
    sub=[(i,j) for i in range(k) for j in range(2*k) if j//2!=i]
    F=list(pm(2*k))
    H={}
    for raw in product(range(2),repeat=2*k*(k-1)):
        A=[list([j%2 for j in range(2*k)]) for _ in range(k)]
        for (i,j),c in zip(sub,raw):A[i][j]=c
        def g(P):return any(all(A[i][a]!=A[i][b] for i,(a,b) in enumerate(R)) for R in permutations(P))
        Z=sum(1<<i for i,P in enumerate(F) if g(P))
        H[Z]=A
    return H

def perms(k=3):
    H=supports(k)
    D={}
    for P in pm(2*k):
        idx=sum(P,())
        T=[pm(2*k).index(tuple(sorted(tuple(sorted((idx[a],idx[b]))) for a,b in F))) for F in pm(2*k)]
        for mask,A in H.items():
            C=sum(1<<T[i] for i in bits(mask))
            if C not in D:
                D[C]=[[x[idx.index(i)] for i in range(2*k)] for x in A]
    return D
def minimal(H):
    Z=[]
    for v in sorted(H,key=pc):
        if not any(c&v==c for c in Z):Z.append(v)
    return Z
def support_edges(k,D):return set(e for i in bits(D) for e in pm(2*k)[i])
if __name__=='__main__':
    H=perms()
    Z=minimal(H)
    print(len(H),len(Z),Counter(pc(z) for z in Z))
    ct=Counter()
    for i,x in enumerate(Z):
        for y in Z[:i]:
            if not x&y:
                k=(pc(x),pc(y))
                ct[k]+=1
                if ct[k]==1:print(x,y,H[x],H[y],support_edges(3,x)&support_edges(3,y))
    print(ct)
