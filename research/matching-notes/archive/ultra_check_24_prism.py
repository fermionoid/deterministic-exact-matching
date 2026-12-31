"""Original prism and independently computed defect costs."""
from itertools import combinations,product
from collections import Counter

# h_i, A_{i+1}A_{i+2}, B_{i+1}B_{i+2}. The tag is internal A xor incidence with A_0.
E=[]
for j in range(3):
    for i in range(3):
        if j==0:u,v=i,i+3
        else:u,v=3*(j-1)+(i+1)%3,3*(j-1)+(i+2)%3
        E.append((u,v,int(j==0),int(j==1)^int(0 in (u,v))))


def test():
    print('edge list',E)
    defects={}
    pm={}
    for F in combinations(range(9),3):
        c=p=0
        D=[0]*6
        for e in F:
            u,v,w,b=E[e]
            D[u]+=1
            D[v]+=1
            c+=w
            p^=b
        if all(D):pm[F]=(c,p)
        if D.count(0)==1:
            u=D.index(2);v=D.index(0)
            e,f=sorted(i%3 for i in F if u in E[i][:2])
            assert e!=f
            key=u,v,e,f
            defects[key]=min(c,defects.get(key,99))
    print('PMs',pm)
    assert len(pm)==4 and pm[0,1,2]==(3,1)
    assert all(pm[k,k+3,k+6]==(1,0) for k in range(3))
    for u in range(6):
        i=u%3
        for v in range(6):
            j=v%3
            if u==v:continue
            if u//3==v//3:
                assert defects[(u,v,min(i,j),max(i,j))]==1
            else:
                a,b=sorted({0,1,2}-{i})
                assert defects[(u,v,a,b)]==0
                if i!=j:
                    k=3-i-j
                    assert defects[(u,v,min(i,k),max(i,k))]==2
    print('minima by cost',Counter(defects.values()))
    # x_u(P_i), normalized by x_u(P_0)=0; exhaustive binary check.
    seen=0
    for values in product(range(2),repeat=12):
        xs=[(0,values[2*i],values[2*i+1]) for i in range(6)]
        if any(sum(x[i] for x in xs)%2 for i in (1,2)):continue
        if not sum(x[u%3] for u,x in enumerate(xs))%2:continue
        seen+=1
        arcs=[(u,v,d-1) for (u,v,i,j),d in defects.items() if any(xs[v]) and xs[u][i]!=xs[u][j]]
        # excluding defects up to 1 would require all directed cycles of d-1 strictly positive
        dist=[0]*6
        for step in range(6):
            z=dist.copy()
            for u,v,a in arcs:z[v]=min(z[v],dist[u]+6*a-1)
            dist,z=z,dist
        assert dist!=z
    print('normalized binary representations passing the demand',seen)


if __name__=='__main__':test()
