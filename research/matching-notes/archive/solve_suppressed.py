"""Exact certificate of suppressed true levels for the two-deletion equations."""
from solve_hole_ray import *
from collections import Counter
from functools import lru_cache


def word_counter(m,E):
    adj=[[] for i in range(m)]
    for u,v,c in E:adj[u].append((v-m,c))
    @lru_cache(None)
    def count(L,R):
        if not L:return Counter({0:1})
        v=(L&-L).bit_length()-1
        out=Counter()
        for j,c in adj[v]:
            if R>>j&1:
                for t,a in count(L^(1<<v),R^(1<<j)).items():out[t+c]+=a
        return out
    def total(U):
        L=R=(1<<m)-1
        for j in U:
            if j<m:L^=1<<j
            else:R^=1<<(j-m)
        return count(L,R)
    return total


def suppress(m,blue,red,t,exact=False,seconds=5,save=None):
    n,E,key=cyclic(m,blue,red)
    Q=Orbit(n,E,key,mode="correct",seconds=seconds)
    J=Q.var[Q.root,t]
    Q.h.changeColBounds(J,0,0)
    A={}
    if exact or m<=14:
        W=word_counter(m,E)
        ref=W(())
        print('true',m,blue,red,t,ref,flush=True)
        if not ref[t]:return
    for (u,d),j in Q.var.items():
        if d in Q.meta[u]:
            if exact:
                val=W(u)[d]
                assert val
                Q.h.changeColBounds(j,val,val)
            else:val=1
            A[j]=val
    Q.h.run()
    if Q.h.getModelStatus()!=hp.HighsModelStatus.kOptimal:
        print("status",Q.h.modelStatusToString(Q.h.getModelStatus()),flush=True)
        return
    bas=Q.h.getBasis()
    supp={i for i,x in enumerate(bas.col_status) if x==hp.HighsBasisStatus.kBasic}
    z=-1
    rhs={i:w for i,w in A.items() if i not in supp}
    rows=[dict(row) for row in Q.rows]
    for row in rows:
        q=sum(row.get(i,0)*w for i,w in rhs.items())
        if q:row[z]=q
    w=null(rows,supp|{z})
    denom=w.pop(z)
    assert denom>0
    w.update({i:a*denom for i,a in rhs.items()})
    assert all(w.get(i,0)>=a*denom for i,a in A.items())
    assert not w.get(J)
    assert all(sum(w.get(j,0)*a for j,a in eq.items())==0 for eq in Q.rows)
    values={(u,d):w[i] for (u,d),i in Q.var.items() if w.get(i,0)}
    print('exact',len(values),max(values.values()).bit_length(),denom,
          {d:c for (u,d),c in values.items() if u==Q.root},flush=True)
    if save:
        with open(save,'w') as f:
            print('scale',denom,file=f)
            for (u,d),c in sorted(values.items()):print(",".join(map(str,u)) or "-",d,c,file=f)
    return values


if __name__=="__main__":
    for x in [False,True]:
        for r in [[1,5],[1,9]]:
            suppress(12,[0,2],r,6,exact=x,save="./suppress_%d_%d.txt"%(int(x),r[-1]))
