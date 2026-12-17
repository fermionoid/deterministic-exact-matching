from ultra_check_259_basis import *
from collections import Counter
def standard(v):return max(v,tuple(-a for a in v))
P=sorted(set(standard(v) for v in product((-1,0,1),repeat=4) if dot(v,v) in (1,2,4)))
Bs=[I for I in combinations(range(len(P)),4) if all(not dot(P[i],P[j]) for i,j in combinations(I,2))]
def solve(triples):
    out={}
    def rec(U,t,j,sol):
        if not U:
            if t:
                for i,b in enumerate(Bs):
                    rec(set(),t-1,j,sol+[b])
            else:out[tuple(sorted((Counter(sum(sol,()))-Counter(triples)).elements()))]=sol
            return
        u=min(U)
        if not t:return
        for b in Bs:
            if u in b:rec(U-set(b),t-1,j,sol+[b])
    rec(set(triples),size,0,[])
    return out
if __name__=='__main__':
 for size in [2,3,4]:
    col=(9,0,1,1,2,2,0,2,0,1)
    M=[[P.index(standard(v)) for (i,j),v in R.items() if c not in (col[i],col[j])] for c in range(3)]
    S=[solve(I) for I in M]
    common=set(S[0])&set(S[1])&set(S[2])
    print(size,len(Bs),[len(A) for A in S],len(common))
    if common:
        x=min(common)
        print('extra',x)
        print('opposite',M)
        for s in S:print(s[x])
        print(P)
        break

