from check_partition import *
from functools import lru_cache
from collections import Counter
def parts(U,p=0):
    if not U:yield ();return
    first=U[0]
    for k in range(2,len(U)+1,2):
        for V in combinations(U[1:],k-1):
            A=(first,)+V
            if all((a-b)%2 for a,b in zip(A,A[1:])):
                W=[x for x in U if x not in A]
                for B in parts(W,p+1):yield (A,)+B

def refine_ms(P):
    if not P:yield ();return
    for A in pairing(list(P[0])):
        for B in refine_ms(P[1:]):yield tuple(sorted(tuple(A)+B))

def mat(n):
    M=list(map(tuple,pairing(list(range(2*n)))))
    index={T:i for i,T in enumerate(M)}
    red={}
    freq=Counter()
    for P in parts(list(range(2*n))):
        if len(P)<2:continue
        freq[len(P)]+=1
        N=sum(1<<index[T] for T in refine_ms(P))
        while N and N.bit_length() in red:N^=red[N.bit_length()]
        if N:red[N.bit_length()]=N
    R=sum(1<<i for i,T in enumerate(M) if not tree(T))
    while R and R.bit_length() in red:R^=red[R.bit_length()]
    print(n,len(M),len(red),freq,R.bit_length(),flush=True)
if __name__=='__main__':
    for n in range(2,8):mat(n)
