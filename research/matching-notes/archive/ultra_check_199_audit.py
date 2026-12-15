"""Direct residue and Euler-tour audit. No mainline code."""
from itertools import product, combinations_with_replacement as multi, permutations
from collections import Counter


def residue_test(b):
    q=b*b-1
    A=(1,2,b,2*b)
    S=1
    mask=(1<<q)-1
    for k in range(1,b):
        T=0
        for a in A:
            T|=S<<a
        S=(T&mask)|(T>>q)
        assert not S&1
        if k==b-2:
            assert S==mask-1-sum(1<<(q-a) for a in A)
    assert S==mask-1


def audit(b):
    q=b*b-1
    m=b-1
    A=(1,2,b,2*b)
    n=24*q+4*m
    r=n//2
    starts=list(range(0,q,b+1))
    assert len(starts)==m
    sums=[{0:()}]
    for _ in range(m):
        sums.append({(x+a)%q:w+(a,) for x,w in sums[-1].items() for a in A})
    old={(c,(c+2*(a-1))%q) for c in range(2) for a in A}
    new={(c,(c-2)%q) for c in range(2)}
    assert len({x for _,x in old|new})==10
    simple={(0,0),(1,1)}
    # Generate every allowed ordered list for these b's.
    if b<=8:
        lists=[w for w in product(A,repeat=m) if (sum(w)+m)%q==0]
    else:
        lists=[w for a in multi(A,m) if (sum(a)+m)%q==0 for w in set(permutations(a))]
    min_capacity=[100]*q
    lowest,highest=100,0
    totals=set()
    for w in lists:
        assert sum(w)==q-m
        # Directed multigraph represented by lists of (destination, special).
        remaining=[26]*q
        graph=[[] for _ in range(q)]
        for s,a in zip(starts,w):
            jump=2*a-1
            for i in range(jump):
                remaining[(s+i)%q]-=1
            graph[s].append(((s+jump)%q,True))
        for g,x in enumerate(remaining):
            assert x>=22
            graph[g].extend([((g+1)%q,False)]*x)
        stack=[(0,None)]
        rev=[]
        while stack:
            v,_=stack[-1]
            if graph[v]:
                stack.append(graph[v].pop())
            else:
                rev.append(stack.pop())
        tour=rev[::-1]
        assert len(tour)==n+1 and tour[0][0]==tour[-1][0]==0
        sizes=[0]*q
        special=[]
        for i in range(n):
            g=tour[i][0]
            z,mark=tour[i+1]
            if mark:special.append(g)
            allowed=old if mark else simple
            assert (0,0) in allowed and (1,(z-g)%q) in allowed
            sizes[g]+=1
        assert sorted(special)==starts
        lowest=min(lowest,min(sizes))
        highest=max(highest,max(sizes))
        assert 22<=min(sizes)<=max(sizes)<=26
        min_capacity=[min(x,y) for x,y in zip(min_capacity,sizes)]
        # Physical edge counts and both degrees in the augmented graph.
        O=U=mx=0
        indeg=[0]*q
        for s,count in enumerate(sizes):
            for spec in (False,True):
                mass=int(s in starts) if spec else count-int(s in starts)
                if not mass:continue
                deg=0
                for color,u in (old|new if spec else simple):
                    g=(s+u)%q
                    deg+=sizes[g]
                    indeg[g]+=mass
                    if spec and (color,u) in new:
                        U+=mass*sizes[g]
                    else:
                        O+=mass*sizes[g]
                mx=max(mx,deg)
        assert mx<=260 and max(indeg)<=60
        totals.add((O,U,mx,max(indeg)))

    def complete(e,marked):
        # No interval formula. Solve t_g-t_{g-1}=I_g-o_g with sum t_g fixed.
        out=[0]*q
        inc=[0]*q
        red=r
        if e is not None:
            s,y,c=e
            out[s]+=1
            inc[y]+=1
            red-=c
        for g,a in marked:
            out[g]+=1
            inc[(g+2*(a-1))%q]+=1
        z=0
        t=[]
        for g in range(q):
            z+=inc[g]-out[g]
            t.append(z)
        start,rem=divmod(red-sum(t),q)
        assert z==0 and rem==0
        for g in range(q):
            t[g]+=start
            assert 0<=t[g]<=min_capacity[g]-out[g]
        assert sum(t)==red
        for g in range(q):
            assert inc[g]+t[g-1]==out[g]+t[g]

    checked=blocked=0
    for sp in (False,True):
        for s in starts if sp else range(q):
            others=[v for v in starts if not sp or v!=s]
            for y,c in product(range(q),range(2)):
                delta=(y-s)%q
                if (c,delta) in (old if sp else simple):continue
                # The other special rows all take blue. Use direct residue DP.
                want=((c-delta-r)*pow(2,-1,q)+len(others))%q
                w=sums[len(others)].get(want)
                if w is None:
                    assert sp and (c,delta) in new
                    blocked+=1
                else:
                    assert not sp or (c,delta) not in new
                    complete((s,y,c),zip(others,w))
                    checked+=1
    assert blocked==2*m
    complete(None,zip(starts,[0]*m))
    print("b",b,"n",n,"tours",len(lists),"size range",lowest,highest,
          "repairs",checked,"U classes",blocked,"degrees and sizes",sorted(totals),flush=True)


if __name__=="__main__":
    for b in range(6,202,2):
        residue_test(b)
    print("residue checks 6 to 200")
    for b in (6,8,10):
        audit(b)

