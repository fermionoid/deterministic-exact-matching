from check_switch import *
from collections import Counter
def swap(M,i,j):
    T=M.copy()
    a,b=M[i];c,d=M[j]
    for U,V in [[(a,c),(b,d)],[(a,d),(b,c)]]:
        T[i]=tuple(sorted(U));T[j]=tuple(sorted(V))
        if tree(T):return T
    raise ValueError(M)
def neighbor(R,i):
    return [j^k^i for j,k in R if j==i or k==i]
def support(M):
    R=exceptions(M,adjacent(M))
    outcome=Counter()
    for i in range(len(M)):
        for j,k in combinations(neighbor(R,i),2):
            allowed=[]
            for x,y in [(j,k),(k,j)]:
                Q=swap(M,i,x)
                L=neighbor(exceptions(Q,adjacent(Q)),y)
                A=[u for u in [i,x] if u in L]
                allowed.append(A)
            outcome[tuple(sorted(map(len,allowed)))]+=1
            if all(allowed) and len(M)<=6:print('multiple',M,i,j,k,allowed)
    return outcome

if __name__=='__main__':
    for n in range(4,8):
        C=Counter()
        for M in pairing(list(range(2*n))):
            if tree(M):C.update(support(M))
        print(n,C,flush=True)
