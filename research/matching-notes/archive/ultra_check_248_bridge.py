"""Exact tiny physical-edge test of the two closed-walk laws."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations,product
from math import prod

# Each row has a blue diagonal (X), red parallel and blue cross edge.
E=[(i,j,c,x) for i in range(2)
   for j,c,x in [(i,0,F(1,4)), (i,1,F(1,2)), (1-i,0,F(1,4))]]
P=[[sum(x for i,j,c,x in E if (i,j)==(a,b)) for b in range(2)] for a in range(2)]
P2=[[sum(P[i][k]*P[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
Q=[[4*P2[i][j]-F(3,2) for j in range(2)] for i in range(2)]
assert Q==[[1,0],[0,1]]
paths={}
for i,j in product(range(2),repeat=2):
    paths[1,i,j]=[((e,),x/P[i][j]) for e,(a,b,c,x) in enumerate(E) if (a,b)==(i,j)]
    paths[2,i,j]=[((e,f),x*y/P2[i][j])
        for e,(a,b,c,x) in enumerate(E) for f,(u,v,d,y) in enumerate(E)
        if (a,b,v)==(i,u,j)]
    for l in (1,2):
        assert sum(p for walk,p in paths[l,i,j])==1


def add(D,B):
    ans=Counter()
    for u,p in D.items():
        for v,q in B.items():
            ans[u+v]+=p*q
    return ans


def bridge(l,i,j):
    ans=Counter()
    for walk,p in paths[l,i,j]:
        ans[sum(E[e][2] for e in walk)]+=p
    return ans


def rings(extra):
    lengths=[2,2]+[1]*extra+[2,2]
    h=sum(lengths)
    pairs=[k for k,l in enumerate(lengths) if l==2]
    patterns=[(set(pairs),F(1,2))]+[(set(p),F(1,12)) for p in combinations(pairs,2)]
    reset=Counter()
    total=Counter()
    marg=[Counter() for _ in range(h)]
    for marks,coin in patterns:
        for nodes in product(range(2),repeat=len(lengths)):
            transitions=list(zip(nodes,nodes[1:]+nodes[:1]))
            mass=prod(F(1,2) if k in marks else P[i][j] if lengths[k]==1 else Q[i][j]
                      for k,(i,j) in enumerate(transitions))
            if not mass:
                continue
            pos=0
            hist=Counter({0:F(1)})
            for l,(i,j) in zip(lengths,transitions):
                for walk,pr in paths[l,i,j]:
                    for t,e in enumerate(walk):
                        marg[pos+t][e]+=mass*coin*pr
                hist=add(hist,bridge(l,i,j))
                pos+=l
            for z,p in hist.items():
                total[z]+=mass*coin*p
                if len(marks)==4:
                    reset[z]+=mass*p
    assert sum(total.values())==sum(reset.values())==1
    assert all(row[e]==E[e][-1]/2 for row in marg for e in range(len(E)))
    assert sum(z*p for z,p in total.items())==F(h,2)
    mean=sum(z*p for z,p in reset.items())
    assert mean!=F(h,2)
    print('h',h,'all-branches mean',F(h,2),'all-reset mean',mean)
    return reset


def two(i,j):
    ans=Counter()
    for k in range(2):
        for z,p in add(bridge(2,i,k),bridge(2,k,j)).items():
            ans[z]+=p/2
    return ans


if __name__=='__main__':
    expected=[rings(0),rings(1)]
    coupled=[Counter(),Counter()]
    for a in range(2):
        for i,j,c,x in E:
            K=two(j,a)
            for idx,H in enumerate([two(a,j),two(a,i)]):
                for z,pr in add(H,K).items():
                    coupled[idx][z+idx*c]+=pr*x/4
    assert coupled==expected
    print('both coupled distributions exact')

