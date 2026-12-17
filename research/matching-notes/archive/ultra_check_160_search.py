"""Independent signed term computation, using only the double occurrence word model."""
from itertools import permutations,combinations,product
from collections import Counter
def layouts(m):
    for rest in permutations(range(1,m)):
        W=(0,)+rest
        for flips in range(0,1<<m,2):
            word=[None]*(2*m)
            for i,w in enumerate(W):
                k=2*w+((flips>>i)&1)
                word[k]=(i-1)%m;word[k^1]=i
            yield W,flips,tuple(word)
def masks(m,word):
    H=[[] for _ in range(m+1)]
    for x in range(1<<m):
        P=[j&1 for j,v in enumerate(word) if x>>v&1]
        if all(v==(j&1) for j,v in enumerate(P)):H[len(P)//2].append(x)
    return H
def terms(W,f):
    m=len(W);L=[]
    for z in range(1<<m):
        U=[i for i in range(m) if (z>>i^z>>((i-1)%m))&1]
        sig=(-1)**sum(W[i]>W[j]for i,j in combinations(U,2))
        values=[]
        for r in range(0,len(U)+1,2):
            v=[0,0]
            for S in combinations(U,r):
                c=sig*(-1)**(r//2)
                for i in S:c*=1 if z>>i&1 else -1
                for i,j in combinations(S,2):c*=(j-i)*(W[j]-W[i])
                phase=sum(f>>i&1 for i in U if i not in S)
                v[phase%2]+=c*(-1)**(phase//2)
            values.append(tuple(v))
        while len(values)<m//2+1:values.append((0,0))
        L.append((len(U),values))
    return L
def total(V):
    return tuple(map(sum,zip(*V))) if V else (0,0)
def bad(W,f,word,H,t,y,L):
    m=len(W)
    k=min(L[x^y][0]for x in H[t]);maxk=max(L[x^y][0]for x in H[t])
    for r in range(0,maxk+1,2):
        A={x:L[x^y][1][r//2] for x in H[t]}
        if not any(total(A.values())):continue
        kept=0;prev=A
        for i in reversed(range(m)):
            J={x:v for x,v in prev.items() if not(x>>i&1)}
            if any(total(J.values())):prev=J
            else:kept|=1<<i
        return r>k,kept not in H[t],(word,t,y,k,maxk,r,kept,A)
    raise ValueError('max vanished')
def scan(top):
    seen=set()
    for m in range(1,top+1):
        cnt=Counter()
        for W,f,word in layouts(m):
            bip=f==0;noadj=all(x!=y for x,y in zip(word,word[1:]));end=word[0]==word[-1]
            H=masks(m,word)
            if max(map(len,H))<=1:continue
            L=terms(W,f)
            for t,G in enumerate(H):
                if len(G)<=1:continue
                for y in range(1<<m):
                    z,e,p=bad(W,f,word,H,t,y,L)
                    if not (e or z):continue
                    k=p[3]
                    for name in (['error'] if e else [])+(['cutoff'] if z else []):
                        cnt[name]+=1
                        for qual in ['basic']+(['positive'] if k else [])+(['zero'] if not y else [])+(['bip'] if bip else [])+(['strict'] if bip and end and noadj else [])+(['strict0'] if bip and end and noadj and not y else []):
                            if (name,qual) not in seen:
                                print(m,name,qual,p,W,f,flush=True)
                                seen.add((name,qual))
        print(m,cnt,flush=True)
if __name__=='__main__':scan(6)
