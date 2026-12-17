from exchange_atlas import *

def sample(n,count,d=.28,k=1,seed=92319,label='free',mode=0,check=True,limit=3):
    rng=Random(seed+n)
    failures=[]
    stats=Counter()
    for _ in range(count):
        E=[]
        sig=0
        start=[(2*i,2*i+1) for i in range(n//2)]
        for i,j in combinations(range(n),2):
            if (i,j) not in start and rng.random()>d:continue
            w=rng.randint(-10,10)
            if label=='red':w=rng.randint(0,1)
            if (w%2 if label=='red' else rng.randrange(2)):sig|=1<<len(E)
            E.append((i,j,w))
        A=Atlas(n,E,sig,k)
        if len(A.true[0])<2:continue
        stats['eligible']+=1
        T=max(A.true[0].values())
        if any((u,A.p(T[1]^(1<<i))) in A.cur and A.cur[u,A.p(T[1]^(1<<i))][1]==T[1]^(1<<i)
               for i in members(T[1]) for u in [A.supp[i]]):
            stats['direct']+=1
            continue
        stats['indirect']+=1
        A.close(local=mode,root_only=True)
        if A.missed(0):
            stats['first_miss']+=1
            if check and mode!=2:
                A=Atlas(n,E,sig,k)
                A.close(local=2,root_only=True)
            if A.missed(0):
                stats['full_miss']+=1
                print('miss',n,sig,E,A.true[0],A.cur.get((0,A.p(T[1]))),flush=True)
                failures.append((n,E,sig))
                if len(failures)>=limit:break
    print(n,label,stats,flush=True)
    return failures

if __name__=='__main__':
    for n in [6,8,10,12,14]:
        sample(n,1000,min(1,5/n),check=False)
