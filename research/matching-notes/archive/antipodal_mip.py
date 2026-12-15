"""Stress the connected-pair lower bound with a planted optimal odd cycle."""
from antipodal_lp import *
from functools import lru_cache

def cycle(n):
    X=[(2*i,2*i+1) for i in range(n)]
    Y=[(2*i+1,2*i+2) if i<n-1 else (0,2*n-1) for i in range(n)]
    return X,Y
def cycles(n,E):
    use={i:[] for i in range(2*n)}
    for e in E:
        i,j=e
        if i^j==1:continue
        use[i].append(e);use[j].append(e)
    def visit(a,b,P,R):
        for e in use[b]:
            v=e[0]^e[1]^b
            if v==a:
                yield P+(e,)
            elif (v//2)>a//2 and v//2 not in R:
                yield from visit(a,v^1,P+(e,),R|{v//2})
    for i in range(n):
        yield from visit(2*i,2*i+1,(),set())

def solve(n,edges,label,limit=1):
    X,Y=cycle(n)
    E=list(dict.fromkeys(Y+list(edges)))
    index={e:i for i,e in enumerate(E)}
    L=list(cycles(n,E))
    W=1000
    inc={p:[] for p in combinations(Y,2)}
    h=hp.Highs()
    h.setOptionValue("output_flag",False)
    h.setOptionValue('time_limit',limit)
    h.setOptionValue("threads",1)
    def col(l,r,i=False):
        j=h.getNumCol()
        h.addCol(0,l,r,0,[],[])
        if i:h.changeColIntegrality(j,hp.HighsVarType.kInteger)
        return j
    def row(R,l,r=hp.kHighsInf):
        h.addRow(l,r,len(R),list(R),list(R.values()))
    for e in E:
        if e in Y:col(W,W)
        else:col(-2*n*W,3*n*W)
    zmax=3*n*n*W
    target=n*W
    # All Y arcs have value W by adding vertex potentials.
    # Negative and positive edge bounds are exploratory.
    for P in L:
        if len(P)==n and set(P)==set(Y):continue
        a=sum(e in label for e in P)%2
        r={index[e]:1 for e in P}
        row(r,1+target*a)
        if a:continue
        if sum(e in Y for e in P)<2:continue
        ind=col(0,1,True)
        r[ind]=zmax
        row(r,-hp.kHighsInf,zmax+target-1)
        for p in inc:
            if p[0] in P and p[1] in P:inc[p].append(ind)
    for Q in inc.values():
        if not Q:return 'empty'
        row({i:1 for i in Q},1)
    h.run()
    if h.getModelStatus()==hp.HighsModelStatus.kOptimal:
        q=h.getSolution().col_value
        print(n,[(e,round(q[index[e]],5),int(e in label)) for e in E],flush=True)
        return 'hit'
    return str(h.getModelStatus())
def stress(n,steps,k,d,seed=9):
    X,Y=cycle(n)
    reverse={tuple(sorted((2*i+1,2*((i-x)%n)))):int(i<x) for i in range(n) for x in range(1,k+1)}
    candidates=[(i,j) for i,j in combinations(range(2*n),2) if (i^j)%2==0]
    R=random.Random(seed)
    stats={}
    for it in range(steps):
        rest=R.sample(candidates,d)
        f=solve(n,list(reverse)+rest,{Y[-1]}|{e for e,x in reverse.items() if x}|{e for e in rest if R.randrange(2)},.4)
        stats[f]=stats.get(f,0)+1
        if f=='hit':return True
    print(n,steps,k,d,stats,flush=True)
if __name__=='__main__':
    for n,k,d in [(5,1,10),(6,1,10),(6,2,10),(7,2,8),(8,2,9)]:
        if stress(n,120,k,d):break
