"""Round 153. No symmetry reduction. Regenerate the 6-track, two-contact test.
The C++ program supplies guesses only. Verification builds a physical cubic
multigraph from scratch, tests each edge cover in integers, checks all tags.
Run in the containing directory. Requires the separately compiled color program.
"""
from itertools import combinations,product
from collections import Counter
import subprocess
from hashlib import sha256
V=range(6)
pairs=list(combinations(V,2))
def require(b):
    if not b:raise ValueError("invalid certificate")

def schedules():
    codes=['0011','0101','0110','1001','1010','1100']
    for T in product(codes,repeat=3):
        W=[]
        for i in V:
            others=sorted(set(V)-{i})
            req={}
            for j,k in combinations(others,2):
                code=T[0 if i<j else (1 if i<k else 2)]
                req[j,k]=[j if b=='0' else k for b in code]
            # Greedily extend all pairwise projections. At most one admissible next
            # letter: if j and k could both come next, their projection disagrees.
            left={j:2 for j in others}
            w=[]
            while left:
                avail=[j for j in left if all(not seq or j not in key or seq[0]==j for key,seq in req.items())]
                if not avail:break
                require(len(avail)==1)
                j=avail[0]
                w.append((j,2-left[j]))
                for key,seq in req.items():
                    if j in key:require(seq.pop(0)==j)
                left[j]-=1
                if not left[j]:del left[j]
            if left:break
            W.append(w)
        if len(W)==6:yield T,W

def build(W,rev,sgn,k):
    # Endpoints of contact (i,j,a) are 4*index(i,j) + 2*a and its mate.
    # Place prefix bits k[a] on the smaller track, 0 on the other.
    E=[]
    for i in V:
        tour=[]
        for j,b in W[i]:
            a=b if i<j else b^rev
            y=pairs.index(tuple(sorted((i,j))))*4+a*2
            enter=y+(0 if i<j else (sgn>>a)&1)
            tour.append((enter,(k>>a)&1 if i<j else 0))
        for h,(u,q) in enumerate(tour):
            v,r=tour[(h+1)%10]
            E.append((u^1,v,q^r^int(h==9)))
    require(len(E)==60)
    adj=[[] for _ in E]
    for a,(u,v,b) in enumerate(E):
        require(u!=v and u^1!=v)
        adj[u].append(a);adj[v].append(a)
    require(all(len(l)==2 for l in adj))
    return E,adj

def check(E,colors):
    require(len(colors)==60 and set(colors)<=set('012'))
    for c in '012':
        used=[0]*60;t=0
        for a,(u,v,b) in enumerate(E):
            if colors[a]==c:
                used[u]+=1;used[v]+=1
                t+=b
        for v in range(0,60,2):
            if used[v]==used[v+1]==0:used[v]=used[v+1]=1
        require(used==[1]*60 and t%2==0)
    for a in range(0,60,10):
        require(sum(e[-1] for e in E[a:a+10])%2==1)

def test():
    Ts=list(schedules())
    tasks=[];jobs=[]
    for T,W in Ts:
        for r,s,k in product(range(2),range(4),range(4)):
            E,adj=build(W,r,s,k)
            tasks.append((T,r,s,k,E))
            jobs.append(' '.join(map(str,[60]+[e[-1] for e in E]+[a for l in adj for a in l])))
    z=subprocess.run(['./ultra_check_153_color','3','2000000'],text=True,input='\n'.join(jobs)+'\n',capture_output=True,check=True).stdout
    sol=z.splitlines()
    require(len(tasks)==len(sol)==4864)
    for (T,r,s,k,E),v in zip(tasks,sol):
        check(E,v)
    print(len(Ts),'schedules',len(sol),'certificates',3*len(sol),'PMs verified')
    print('colors used',Counter(len(set(v)) for v in sol))
    print('certificate stream sha256',sha256(z.encode()).hexdigest())
if __name__=='__main__':test()
