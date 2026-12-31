from ultra_check_39_halves import *
def canon(M,n):
    return min(tuple(sorted(tuple(sorted(((x*s+t)%n,(y*s+t)%n))) for x,y in M))
               for s in (1,-1) for t in range(n))
@lru_cache(None)
def trees(n):
    if n==2:return {((0,1),)}
    out=set()
    for M in trees(n-2):
        for v in range(n-2):
            d=[i+(i>=v)+(i>v) for i in range(n-2)]
            T=tuple((d[i],d[j]) for i,j in M)+((v,v+2),)
            out.add(canon(T,n))
    return out

def sides(n,k):
    out=defaultdict(set)
    for T in trees(n):
        choices=[e for e in T if min(e[1]-e[0],n-e[1]+e[0])>2]
        for E in combinations(choices,(n-k)//2):
            best=None
            for s in (1,-1):
                for t in range(n):
                    H=tuple(sorted(tuple(sorted(((i*s+t)%n,(j*s+t)%n))) for i,j in E))
                    if best is None or H<best:best=H
            out[best].add(E)
    for H in out:
        P=tuple(i for i in range(n) if i not in {x for e in H for x in e})
        f={x:y for e in H for x,y in (e,e[::-1])}
        R=[]
        for s in (0,1):
            rem=set(P); pairs=[];used=set()
            while rem:
                u=min(rem);rem.remove(u)
                v=(u+(1 if u%2==s else -1))%n
                while v in f:
                    used.update((v,f[v]));v=f[v]
                    v=(v+(1 if v%2==s else -1))%n
                rem.remove(v)
                pairs.append((P.index(u),P.index(v)))
            if len(used)!=n-k:break
            R.append(tuple(pairs))
        if len(R)!=2:continue
        ok=tuple(Q for Q in pairings(tuple(range(k))) if tree(H+tuple((P[i],P[j]) for i,j in Q)))
        assert ok
        yield (n,H,P,tuple(R),ok)
if __name__=='__main__':
    for n in range(6,19,2):
        T=list(sides(n,6))
        print(n,len(trees(n)),len(T),Counter((S[3][0]==S[3][1],len(S[4])) for S in T),flush=True)
