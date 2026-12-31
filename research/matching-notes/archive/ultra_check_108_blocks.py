"""Independent checks for clean_interval.md. No input files, standard Python 3."""
from collections import Counter
from itertools import combinations, product

def edge(a,b):
    assert a != b
    return tuple(sorted((a,b)))

def steps(P):
    return [edge(a,b) for a,b in zip(P,P[1:])]

def ring(C):
    return steps(C+C[:1])

def matchings(E):
    adj={}
    for u,v in E:
        adj.setdefault(u,[]).append(v)
        adj.setdefault(v,[]).append(u)
    def visit(S,M):
        if not S:
            yield tuple(M)
            return
        u=min(S)
        for v in adj[u]:
            if v in S:
                yield from visit(S-{u,v}, M+[edge(u,v)])
    return list(visit(set(adj),[]))

def crossing(C,paths):
    pairs=[tuple(sorted((C.index(p[0]),C.index(p[-1])))) for p in paths]
    assert sorted(i for t in pairs for i in t)==list(range(len(C)))
    adj=[set() for _ in paths]
    for a,b in combinations(range(len(paths)),2):
        x,y=pairs[a]
        u,v=pairs[b]
        if (x<u<y)!=(x<v<y):
            adj[a].add(b)
            adj[b].add(a)
    def reach(i,j):
        R={i}
        while True:
            T=R.union(*(adj[v] for v in R))-{j}
            if R==T:return R
            R=T
    assert len(reach(0,-1))==len(paths) and sum(map(len,adj))==2*(len(paths)-1)
    def deletions(i):
        x,y=pairs[i]
        neighbors=sorted(adj[i],key=lambda j:next(t for t in pairs[j] if x<t<y))
        for a,b in zip(neighbors,neighbors[1:]):
            yield reach(a,i)|reach(b,i)
    return [list(deletions(i)) for i in range(len(paths))]

# e, f, h, t. Spokes at 4 and 6 and the direct edge 37 carry the nonzero labels.
P=[[0,8,9,2],[4,8,9,6],[1,5],[3,7]]
lab={(4,8),(6,9),(3,7)}
PC=list(range(8))
PE=set(ring(PC)).union(*(steps(p) for p in P))
PM=matchings(PE)
assert len(PM)==6 and all(len(set(x)&set(y))==1 for x,y in combinations(PM,2))
assert all(len(set(x)&lab)%2==0 for x in PM)

def cut_patch(C,D,weights):
    # subtract a vertex potential to keep both phases free, charge 100 per excess edge
    pot={v:(-1)**i for i,v in enumerate(D)}
    for (x,y) in weights:
        weights[x,y]+=100*(int((x in C)!=(y in C))-pot.get(x,0)-pot.get(y,0))

def model(x,y,d,e,r=7):
    # Two ears. x,y are deleted vertices of block 0, d,e the missing ones in the ears.
    C=PC[:]
    F=[(8,9)]
    paths=[p[:] for p in P]
    names=[{(0,i)} for i in range(4)]
    labels=set(lab)
    cuts=[]
    for j,X,A in [(1,x,d),(2,y,e)]:
        u=10*j
        D=[u+(A+i)%8 for i in range(1,8)]
        S=set(D+[u+8,u+9])
        cuts.append((S,D,X,A))
        i=C.index(X)
        C[i:i+1]=D
        F.append((u+8,u+9))
        labels.update((a+u,b+u) for a,b in lab)
        k=next(i for i,p in enumerate(paths) if X in (p[0],p[-1]))
        for l,p in enumerate(P):
            q=[v+u for v in p]
            if A not in (p[0],p[-1]):
                paths.append(q)
                names.append({(j,l)})
                continue
            s=paths[k]
            if s[0]==X:s=s[::-1]
            if q[-1]==A+u:q=q[::-1]
            left,right=edge(s[-2],X),edge(q[1],A+u)
            if (left in labels)!=(right in labels):
                labels.add(edge(s[-2],q[1]))
            labels.difference_update({left,right})
            paths[k]=s[:-1]+q[1:]
            names[k].add((j,l))
    assert all(len(p)%2==0 and len(p)==len(set(p)) for p in paths)
    T=crossing(C,paths)
    non=[steps(p)[::2] for p in paths]
    assert all(set(steps(p)[1::2])<=set(F) for p in paths)
    nonedges=[a for q in non for a in q]
    assert len(nonedges)==len(set(nonedges))==16 and labels<=set(nonedges)
    w={a:0 for a in ring(C)+F}
    w.update({a:1 for a in nonedges})
    for S,D,_,_ in cuts:cut_patch(S,D,w)
    assert all(not w[a] for a in ring(C)+F)
    assert sum(w[a] for a in nonedges)==16 and len(labels)%2==1
    M=matchings(w)
    odd=[sum(w[a] for a in m) for m in M if len(set(m)&labels)%2]
    assert all(sum(w[a] for a in m)>=0 for m in M) and min(odd,default=999)>16
    b=Counter({a:(r-1)//2 for a in ring(C)})
    b.update({a:r-2 for a in F})
    b.update(nonedges)
    def project(z):
        # Each P solution weight is (sum on its 5 edges - r)/4.
        bits=[]
        for j in range(3):
            def point(t):
                if j==0:
                    return next((X for S,_,X,_ in cuts if t in S),t)
                S,D,X,A=cuts[j-1]
                return t-j*10 if t in S else A
            Z=Counter()
            for (a,b),h in z.items():
                s,t=point(a),point(b)
                if s!=t:Z[edge(s,t)]+=h
            assert set(Z)<=PE
            lam=[sum(Z[a] for a in m)-r for m in PM]
            assert min(lam)>=0 and sum(lam)==4*r
            assert all(sum(v for v,m in zip(lam,PM) if a in m)==4*Z[a] for a in PE)
            assert len(set(v%4 for v in lam))==1 and lam[0]%2==0
            bits.append(lam[0]%4//2)
        assert sum(bits)%2==sum(z[a] for a in labels)%2
        return tuple(bits)
    assert project(b)==(1,1,1)
    res=[]
    for j in range(3):
        ix=lambda i: next(l for l,v in enumerate(names) if (j,i) in v)
        ds=[s for s in T[ix(2)] if {ix(3),ix(1)}<=s and ix(0) not in s]
        assert len(ds)==1
        D=ds[0]
        X={v for i in D for v in (paths[i][0],paths[i][-1])}
        starts=[i for i,t in enumerate(C) if t in X and C[i-1] not in X]
        assert len(starts)==2
        B=[]
        for i in starts:
            run=[]
            while C[i%len(C)] in X:
                run.append(C[i%len(C)])
                i+=1
            assert len(run)%2==0
            B+=steps(run)[::2]
        assert len(B)==len(D)
        q=Counter()
        for i in D:
            q.update(non[i])
            q.subtract(steps(paths[i])[1::2])
        q.subtract(B)
        assert sum(w[a]*v for a,v in q.items())==sum(len(non[i]) for i in D)
        both=[]
        for sign in (-1,1):
            z=Counter({a:v+sign*q[a] for a,v in b.items()})
            assert min(z.values())>=0
            both.append(project(z))
        assert both[0]==both[1] and both[0][j]==0
        bit=sum(q[a] for a in labels)%2
        if j:assert bit==1
        res.append((len(D),bit,both[0]))
    return len(M),len(odd),min(odd,default=None),res

def examples():
    # [-inf], and [+2] where the exterior wins.
    for chords,out in [([(0,3)],False),([(0,3),(1,5),(2,4)],True)]:
        R=list(range(6))
        w=dict.fromkeys(ring(R),0)
        w.update(dict.fromkeys(chords,1))
        labels={chords[-1] if not out else chords[1]}
        if out:
            w.update(dict.fromkeys(ring([6,7,8,9]),0))
            labels.add((7,8))
            w[7,8]=1
        M=matchings(w)
        rows=[]
        for m in M:
            if len(labels&set(m))%2==0:continue
            cost=sum(w[a] for a in m)
            A=[a for a in chords if a in m]
            if not A or (7,8) in m:
                rows.append((cost,"outside"))
                continue
            ds=crossing([v for v in R if any(v in a for a in A)],A)
            best=max((sum(w[A[i]] for i in S) for cuts in ds for S in cuts
                      if sum(A[i] in labels for i in S)%2),default="-inf")
            rows.append((cost,best))
        print("boundary",len(M),rows)
        assert min(row[0] for row in rows)==1
        assert [s for s in rows if s[1]!="outside"]==([(3,2)] if out else [(1,"-inf")])

if __name__=="__main__":
    examples()
    for data in [(0,3,1,1),(0,3,3,3)]: print("triple",data,model(*data))
    totals=Counter()
    for x,y in combinations(range(8),2):
        for d,e in product(range(8),repeat=2):
            count,no,g,res=model(x,y,d,e)
            totals[res[0][1],res[1][1],res[2][1]]+=1
    print("all",sum(totals.values()),dict(totals))

