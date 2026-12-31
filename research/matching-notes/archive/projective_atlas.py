"""Generate instances with a prescribed family of negative alternating circuits."""
from exchange_atlas import *
import highspy as hp

def project(r,rng):
    pairs=list(combinations(range(r),2))
    n=len(pairs)
    E=[(2*i,2*i+1,0) for i in range(n)]
    for z in range(r):
        J=[i for i,p in enumerate(pairs) if z in p]
        rng.shuffle(J)
        S=[2*i+rng.getrandbits(1) for i in J]
        A=[(i,j^1,0) for i,j in zip(S,S[1:]+S[:1])]
        E.extend(A)
    return 2*n,E

def allcovers(n,E):
    inc=[0]*n
    edge=[]
    for i,(a,b,c) in enumerate(E):
        edge.append((1<<a)|(1<<b))
        inc[a]|=1<<i
        inc[b]|=1<<i
    @lru_cache(None)
    def H(V):
        if not V:return [0]
        v=(V&-V).bit_length()-1
        return [x|(1<<i) for i in members(inc[v]) if (edge[i]&V)==edge[i] for x in H(V^edge[i])]
    Y=H((1<<n)-1)
    H.cache_clear()
    return Y

def build(r,n,E,allM,rng):
    offset=n//2
    sig=0
    for z in range(r):
        a=rng.getrandbits(r-2)
        a|=int(not bits(a)%2)<<(r-2)
        sig|=a<<(z*(r-1))
    h=hp.Highs();h.setOptionValue('threads',1);h.setOptionValue('output_flag',False)
    for j in range(len(E)-offset):h.addCol(rng.randint(-10,10),-120,120,0,[],[])
    for z in range(r):
        h.addRow(-hp.kHighsInf,-1,r-1,[z*(r-1)+i for i in range(r-1)],[1]*(r-1))
    for M in allM:
        x=M>>offset
        if x and not bits(x&sig)%2:
            S=list(members(x))
            h.addRow(1,hp.kHighsInf,len(S),S,[1]*len(S))
    h.run()
    if h.getModelStatus()!=hp.HighsModelStatus.kOptimal:return
    vals=h.getSolution().col_value
    w=[round(10000*v)+rng.randint(-50,50) for v in vals]
    A=E[:offset]+[(a,b,w[i]) for i,(a,b,c) in enumerate(E[offset:])]
    return n,A,sig<<offset

def run(r,num,tries,seed):
    rng=Random(seed)
    count=Counter()
    for j in range(num):
        n,E=project(r,rng)
        allM=allcovers(n,E)
        count['max']=max(count['max'],len(allM))
        for k in range(tries):
            x=build(r,n,E,allM,rng)
            if not x:continue
            count['success']+=1
            A=Atlas(*x)
            assert A.true[0][0]==(0,(1<<(n//2))-1)
            A.close(local=0,ideal=True,root_only=True)
            if A.missed(0):
                count['miss']+=1
                print("MISS",x,flush=True)
                A=Atlas(*x)
                A.close(local=2,ideal=True,root_only=True)
                if A.missed(0):
                    print("HARD",x,flush=True)
                    return x
            break
        if not j%10:print(r,j,count,flush=True)
    print("done",r,count,flush=True)

if __name__=="__main__":
    import sys
    run(*map(int,sys.argv[1:]))
