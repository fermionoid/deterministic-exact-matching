from itertools import permutations, combinations
from random import Random
def inspect(n,firsts,P):
    # P[i]>=0 is ordinary core successor; P[i]=-j-1 is dummy position before group head j.
    D=[]
    for i,j in enumerate(P):
        if j<0:row=[(-1-j,1)]
        else:row=[(j,0)]+([(j+1,1)] if j+1<n and j+1 not in firsts else [])
        if any(i==v for v,w in row):return
        D.append(row)
    Cyc=[]
    def dfs(root,u,S,cost):
        for v,w in D[u]:
            if v==root:Cyc.append((S,cost+w))
            if v>root and not (S>>v&1):dfs(root,v,S|(1<<v),cost+w)
    for i in range(n):dfs(i,i,1<<i,0)
    if any(not w for x,w in Cyc):return
    pack=[(0,0,1)]
    for A,c in Cyc:pack+=[(S|A,w+c,-e) for S,w,e in pack if not S&A]
    key=max((S.bit_count(),-w) for S,w,e in pack)
    out=[(S,w,e) for S,w,e in pack if (S.bit_count(),-w)==key]
    if len(out)>1 and sum(e for S,w,e in out)==0:return key,out,Cyc
if __name__=='__main__':
    rand=Random(157)
    for n in range(5,15):
        for trial in range(100000):
            roots=sorted(rand.sample(range(n),rand.randint(1,n//2)))
            # first choose disjoint ordinary paths
            T=list(range(n));rand.shuffle(T)
            P=[None]*n
            cuts=sorted(rand.sample(range(1,n),len(roots)-1))+[n]
            chosen=[0]+rand.sample(range(1,n),len(roots)-1)
            rand.shuffle(chosen)
            for i,v in enumerate(T):
                if i+1 in cuts:P[v]=-1-chosen.pop()
                else:P[v]=T[i+1]
            F={-1-a for a in P if a<0}
            ans=inspect(n,F,P)
            if ans:
                print(n,F,P,ans)
                raise SystemExit()
        print('none',n,flush=True)
