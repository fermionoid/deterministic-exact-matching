"""Independent exact audit. States printed as (column,t,k), physical hole v=2*column."""
from collections import Counter,defaultdict
from functools import lru_cache
D=(7,0,1,6,20,3,13,10,23,12,8,5,11,24,4,18,14,2,16,9,22,17,21,19,15)
def red(i,j):return int(i+1!=j)
def chord(i,j):return int(j not in (i,i+1))

def count(n,arcs,full=False):
    # n path rows; in full case order is n+1, including the removed row n.
    N=n+int(full)
    @lru_cache(None)
    def visit(free):
        if not free:return Counter({(0,0):1})
        i=N-free.bit_count();out=Counter()
        choices=[(i,0),((i+1)%(n+1),1)]
        if i in arcs:choices.append((arcs[i],2))
        for j,c in choices:
            if free>>j&1:
                for (a,b),u in visit(free^(1<<j)).items():
                    out[a+(c==0),b+(c==1)]+=u
        return out
    Z=visit((1<<(n+1))-1-int(not full))
    return Counter({(a,b,N-a-b):u for (a,b),u in Z.items()})

def run(n,w,blocks,alpha,beta,c,d,t0,k0,mult,perm=(),red_only=False):
    H=2*w-1
    D0={0:w,w-1:H,H:n}
    for j,l in blocks:
        assert j+l-1 not in D0
        D0[j+l-1]=j
    assert len(D0)==len(set(D0.values()))
    assert all(chord(i,j) for i,j in D0.items())
    A=t0-k0;B=n-t0
    print('n',n,'source',(0,t0,k0),'A,B,D',A,B,k0)
    if perm:
        assert len(perm)==n+1 and sorted(perm)==list(range(n+1))
        for r in [0,1]:
            seen=set();i=0
            while i not in seen:
                seen.add(i);i=(perm[i]-r)%(n+1)
            assert len(seen)==n+1 and i==0
        assert all(perm[i]==j for i,j in D0.items())
        Z=count(n,dict(enumerate(perm)),True)
        print('full',sum(Z.values()),'fixed B',sorted((h,u) for h,u in Z.items() if h[1]==B+1))
        assert Z[A,B+1,k0]==0
        D0=dict(enumerate(perm[:-1]))
    Z=count(n,D0)
    print('near',sum(Z.values()),'fixed B',sorted((h,u) for h,u in Z.items() if h[1]==B))
    assert Z[A,B,k0]==0
    if red_only:
        assert all(h[1]!=B for h in Z)
        full_counts=count(n,D0,True)
        print('full sparse',sum(full_counts.values()),'fixed B',sorted((h,u) for h,u in full_counts.items() if h[1]==B+1))
        assert all(h[1]!=B+1 for h in full_counts)

    def meet(pattern):
        assert len(pattern)==len(blocks)
        X=Counter({(i,(i if i!=H else n)):mult for i in range(n)})
        for (j,l),z in zip(blocks,pattern):
            for r in range(j,j+l):
                X[r,r]-=z
                X[r,r+1 if r<j+l-1 else j]+=z
        return +X
    def state(X):
        r=[0]*n;col=[0]*(n+1);t=k=0
        for (i,j),z in X.items():
            assert 0<=i<n and 0<=j<=n and z>=0
            assert j in (i,i+1) or D0.get(i)==j
            r[i]+=z;col[j]+=z;t+=z*red(i,j);k+=z*chord(i,j)
        assert r==[mult]*n and sorted(col)==[0]+[mult]*n
        assert t%mult==k%mult==0 and 0<=k<=t<=mult*n
        return col.index(0),t//mult,k//mult
    ins=defaultdict(Counter);outs=defaultdict(Counter)
    parents=defaultdict(set);succ=defaultdict(set)
    def validate(before,after):
        v,t,k=state(before);u,s,l=state(after)
        assert k>0
        i=v if t>v else v-1
        assert 0<=i<n and before[i,u]==mult and after[i,v]==mult
        assert s==t+red(i,v)-red(i,u) and l==k-chord(i,u)
        assert before+Counter({(i,v):mult})==after+Counter({(i,u):mult})
        ins[u,s,l].update(after);outs[v,t,k].update(before)
        parents[u,s,l].add((v,t,k));succ[v,t,k].add((u,s,l))
    def pre(X,path):
        for v,u in reversed(list(zip(path,path[1:]))):
            assert state(X)[0]==u and X[v,v]==mult
            prev=X.copy();prev[v,v]-=mult;prev[v,u]+=mult
            validate(prev,X);X=prev
        assert state(X)==(0,t0,k0)
    def post(X):
        states=[state(X)]
        while True:
            v,t,k=state(X)
            if not k:
                assert t==v and X==Counter({(i,i+(i>=v)):mult for i in range(n)})
                break
            i=v if t>v else v-1
            j,= [j for (r,j),z in X.items() if r==i and z]
            Y=X.copy();Y[i,j]-=mult;Y[i,v]+=mult
            validate(X,Y);X=Y;states.append(state(X))
        return states
    X,Y,C,E=map(meet,(alpha,beta,c,d))
    h=state(X)
    assert h[0]==H and h==state(Y)==state(C)==state(E) and X+Y==C+E
    pre(X,[0]+list(range(w,H+1)))
    pre(Y,list(range(w))+[H])
    p=post(C);q=post(E)
    print('merge',h,'suffixes',p,q)
    for j in set(ins)&set(outs):assert ins[j]==outs[j]
    assert set(outs)-set(ins)=={(0,t0,k0)}
    assert set(ins)-set(outs)=={p[-1],q[-1]}
    merge={j for j in parents if len(parents[j])>1}
    print('indegree two',sorted(merge),'outdegree two',sorted(j for j in succ if len(succ[j])>1))
    if n!=42:assert merge=={h}
    else:assert merge=={h,(28,21,3),(18,15,2),(10,9,1)}

if __name__=='__main__':
    run(42,9,[(1,2),(3,2),(10,3),(13,3),(18,5),(23,5),(28,7),(35,7)],
        [4,4,0,0,1,1,3,3],[0,0,4,4,3,3,1,1],[4,0,4,0,4,0,4,0],[0,4,0,4,0,4,0,4],21,6,4)
    for n,perm in [(22,()),(24,D)]:
        run(n,7,[(1,2),(3,3),(8,3),(11,2),(14,3),(17,5)],
            [2,2,0,0,1,1],[0,0,2,2,1,1],[2,0,0,2,0,2],[0,2,2,0,2,0],n-12,5,2,perm)
    run(30,10,[(1,3),(4,4),(11,4),(15,3),(20,4),(24,6)],
        [2,2,0,0,1,1],[0,0,2,2,1,1],[2,0,0,2,0,2],[0,2,2,0,2,0],12,5,2,red_only=True)

