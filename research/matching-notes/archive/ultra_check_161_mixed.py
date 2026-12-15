"""Special cancellations, including both Gaussian coordinates at r=2."""
from ultra_check_161_verify import test,stats,main,check
from ultra_check_160_search import terms,masks,total
cases=[((0,1,2,3,4),14,1,1,0,4,16),
       ((0,2,4,1,3),0,2,1,2,4,17),
       ((0,1,2,3,4,5),30,1,23,2,3,8)]
for W,f,t,y,r,i,expected in cases:
    m=len(W);word=[None]*(2*m)
    for j,w in enumerate(W):
        u=2*w+((f>>j)&1)
        word[u]=(j-1)%m;word[u^1]=j
    X=masks(m,word)[t]
    L=terms(W,f)
    A={x:L[x^y][1][r//2] for x in X}
    check(all(not any(total(L[x^y][1][h] for x in X))for h in range(r//2)))
    check(any(total(A.values())))
    B={x:v for x,v in A.items() if x < 1<<i}
    check(not any(total(B.values())) and any(any(v)for v in B.values()))
    test(W,f,word,[y],[t],[r,r+1,None],r)
    ref={j for j in range(m)if y>>j&1}
    z=main.find(word,t,r,ref)
    check(sum(1<<j for j in z)==expected)
    print(word,'t',t,'ref',ref,'degree',r,'terms',A,'forcing',i,'result',z)
print(stats)

