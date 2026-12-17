from grid_cycle import *
from collections import defaultdict

def records(A):
    (x,X),(y,Y)=sorted(A.true[0].values())
    if not X^Y:return
    g,XX,YY=grid(A);n=len(XX)
    for i in range(n):
        P=X;U=0
        for d in range(n):
            j=(i+d)%n
            P^=XX[j]
            U^=A.supp[XX[j].bit_length()-1]
            V=A.true[U]
            Q=X^Y^P # off-C edges P=X=Y
            if V[A.p(P)][1]!=P:
                Z=V[A.p(P)][1]
                parts=[]
                ai=next(members(A.supp[XX[i].bit_length()-1]&A.supp[YY[i-1].bit_length()-1]))
                for _,D in A.paths(Z,Q):
                    flags=bits(D)%2
                    c=A.w(Z&D)-A.w(Q&D)
                    parts.append((flags,A.p(D),c,D,any(z in list(members(A.inc[ai])) for z in members(D))))
                assert sum(k for k,*_ in parts)==2
                a,b=sorted([r for r in parts if r[0]],key=lambda z:not z[-1])
                assert a[-1] and not b[-1]
                rest=[r for r in parts if not r[0]]
                other=g[(j+1)%n][n-2-d]
                yield (i,d),dict(a=a,b=b,rest=rest,other=other,P=P,Z=Z,Q=Q,U=U)
            if d+1<n:
                P^=YY[j]
                U^=A.supp[YY[j].bit_length()-1]

def get(r,stats,ex):
    A=Atlas(*r)
    if len(A.true[0])<2:return
    D=dict(records(A))
    stats['instances']+=1;stats['bad']+=len(D)
    n=bits(A.true[0][0][1]^A.true[0][1][1])//2
    def key(k,i,d):
        stats[k]+=1
        if k not in ex:
            ex[k]=r,i,d
            if k in ['D','E','ED','D-good','D-multi','E-both-good']:
                print(k,r,i,d,D[i,d],flush=True)
    for (i,d),v in D.items():
        if v['a'][1]==v['b'][1]:
            key('D',i,d)
            if v['other']>=0:key('D-good',i,d)
            if v['other']==1:key('D-direct',i,d)
        if len(v['rest'])>1:
            key('multiple',i,d)
            if sum(a[1] for a in v['rest'])>=2:key('D-multi',i,d)
            if v['other']>=0:key('multiple-good',i,d)
        for item,label in [((i,d+1),'a'),(((i-1)%n,d+1),'b')]:
            if item not in D:continue
            w=D[item];stats['neighbors']+=1
            if v[label][1]!=w[label][1]:
                key('E',i,d)
                if v['a'][1]!=v['b'][1] and w['a'][1]!=w['b'][1]:
                    key('ED',i,d)
                    if v['other']>=0 and w['other']>=0:key('E-both-good',i,d)
    return A
if __name__=='__main__':
    rng=Random(11398);stats=Counter();ex={}
    for n in range(3,12):
        for it in range(400):
            q=fixed(n,rng.randrange(3,2*n+2),rng,it%4,sparse=it%2,nonzero=True)
            if q:get(q,stats,ex)
        print('n',n,stats,flush=True)
