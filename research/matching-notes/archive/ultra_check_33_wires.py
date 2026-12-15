from itertools import combinations
from collections import Counter

def mesh(n):
    E=[]
    def add(a,b,c=0,p=0):
        E.append((a,b,c,p))
    for i in range(n):add((2*i-1)%(2*n),2*i,0,int(i==0))
    for i in range(n):add(2*i,2*i+1,1)
    v=2*n;T={}
    for i,j in combinations(range(n),2):
        T[i,j]=v;T[j,i]=v+1
        add(v,v+1)
        v+=2
    for i in range(n):
        cur=2*i
        for j in reversed(range(n)):
            if j==i:continue
            add(cur,T[i,j])
            cur=T[j,i]
        add(cur,2*i+1,0,1)
    return v,E

def enumerate_matches(v,E,keep):
    adj=[{} for _ in range(v)]
    for i,(a,b,c,p) in enumerate(E):
        adj[a][b]=i
        adj[b][a]=i
    M=[]
    def go(V):
        if not V:
            keep(list(M));return
        a=min(V,key=lambda v:sum(b in V for b in adj[v]))
        for b,i in adj[a].items():
            if b in V:
                M.append(i);go(V-{a,b});M.pop()
    go(set(range(v)))

def run(n):
    v,E=mesh(n)
    stat=Counter();examples=[]
    def process(M):
        c=sum(E[i][2] for i in M)
        p=sum(E[i][3] for i in M)%2
        stat[c,p]+=1
        if p==0 and c<n and len(examples)<1:examples.append((sorted(M),[E[i][:2] for i in M]))
    enumerate_matches(v,E,process)
    print(n,dict(stat),examples,flush=True)

if __name__=='__main__':
    for n in range(2,5):run(n)
