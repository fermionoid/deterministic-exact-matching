"""Round 191. Check both slice bounds and every row exactly.
Only imports the independent round-190 physical enumeration and its 50-state table.
"""
from ultra_check_190_verify import *
from functools import lru_cache
order=(42,5,39,2,15,0,4,47,48,45,17,18,36,14,33,27,28,12,26,24,46,40,1,29,23,11,21,38,8,41,50,37,44,34,49,3,25,20,16,32,19,7,35,43,30,10,9,31,22,13,6)
assert sorted(order)==list(range(51))
H=tuple(order.index(j) for j in range(50,41,-1))
C=1<<H[2] | 1<<H[7]  # bits for ranks 48 and 43
@lru_cache(None)
def W(M):
    return sum(1<<r for i,r in enumerate(order) if M>>i&1)

def universal(positive,negative):
    # Linear inequality sum of positive masks' costs >= sum of negative masks' costs.
    # Work in physical edge identity space. The largest nine stay in rank order.
    coeff=[sum(x>>i&1 for x in positive)-sum(x>>i&1 for x in negative) for i in range(51)]
    seq=[coeff[i] for i in H]+sorted(coeff[i] for i in range(51) if i not in H)
    t=0
    for a in seq:
        t=2*t+a
        assert t>=0
    return t

def check(Z,Y):
    lo,up=-10**50,10**50
    byholes=defaultdict(dict)
    for (a,b,h),v in Z.items():byholes[a,b][h]=min(v,key=W),max(v,key=W)
    for (a,b,h),M in Y.items():
        U=byholes[a,b]
        pairs=[(f,tuple(2*i-j for i,j in zip(h,f))) for f in U]
        pairs=[(f,g) for f,g in pairs if f<g and g in U]
        l,r=min(((U[f][0],U[g][0]) for f,g in pairs),key=lambda p:W(p[0])+W(p[1]))
        x,y=max(((U[f][1],U[g][1]) for f,g in pairs),key=lambda p:W(p[0])+W(p[1]))
        val=W(M)+W(C)
        lo=max(lo,(W(l)+W(r)+1)//2-W(M))
        up=min(up,(W(x)+W(y))//2-W(M))
        assert W(l)+W(r)<=2*val<=W(x)+W(y)
        universal([M,C,M,C],[l,r])
        universal([x,y],[M,C,M,C])
    print('fractional midpoint sufficient interval for sample',lo,up)
    assert lo<=W(C)<=up
    lower=-10**50;tested=0;old=Counter()
    for u in range(n+1):
        for v in range(n+1-u):
            h=u,v,n-u-v
            t=[sub(h,c) for c in range(3)]
            for a in range(n):
                for i in range(n):
                    left=[((a,F[c][i],t[c]),edge(i,c)) for c in range(3)]
                    right=[((G[c][i],a,t[c]),edge(G[c][i],c)) for c in range(3)]
                    for row in (left,right):
                        if a==i:row.append(((-1,-1,h),0))
                        true=Counter();fake=[];prices=[]
                        for key,e in row:
                            if key in Z:
                                for m in Z[key]:
                                    assert not (m&e)
                                    true[m|e]+=1
                                prices.append(min(map(W,Z[key]))+W(e))
                            elif key in Y:
                                M=Y[key]
                                assert not (M&e)
                                fake.append(M|e);prices.append(W(M)+W(C)+W(e))
                        old[bool(true),len(fake)]+=1
                        if true:
                            assert set(true.values())=={2}
                            for m in fake:
                                r=min(true,key=W)
                                lower=max(lower,W(r)-W(m))
                                universal([m,C],[r]);tested+=1
                        elif fake:assert len(fake)==2 and fake[0]==fake[1]
                        if prices:assert prices.count(min(prices))>=2
    print('row lower bound, sample offset, mixed comparisons',lower,W(C),tested)
    print('row types',old,'total',sum(old.values()))
    print('false full',target,'value',W(C)+W(Y[-1,-1,target]))
    print('ranks 50 down to 42',[(i//3,'ABD'[i%3]) for i in H])
if __name__=='__main__':
    graph()
    Z=enumerate_real();Y=virtual(Z)
    check(Z,Y)

