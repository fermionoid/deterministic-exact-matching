from ultra_check_04_verify import E0,Graph,ids,parity,reduce,basis
from ultra_check_04_red import P
G48=[1,0,1,0,2,0,0,0,0,3,0,0,1,0,1,1,0,0,0,0,3,-2,5,0,-3,1,1,0,1,0]
G36=[0,0,2,0,1,0,1,1,0,2,0,0,1,0,2,0,-1,0,0,0,1,0,4,1,-1,0,1,0,1,0]
def make(w):
    E,L=[],[]
    v=20
    for (i,j,_),c in zip(E0,w):
        z=2*max(c-1,-c,0)
        q=[i]+list(range(v,v+z))+[j]
        v+=z
        L.append(list(range(len(E),len(E)+z+1)))
        for t,(a,b) in enumerate(zip(q,q[1:])):
            E.append((a,b,int(c>0 and t%2==0 or c<0 and t%2==1)))
    return E,L
def image(M,L):
    return sum(1<<f for e,path in enumerate(L) for f in path[0 if M>>e&1 else 1::2])
if __name__=='__main__':
    strict=[((w+3)<<40)+64*(1<<i)+(w%2) for i,w in enumerate(G48)]
    for wt,t in [(G48,7),(strict,(37<<40)+64*1023+3)]:
        x,miss,U,V,split,p,stats=Graph(E0).run(wt,t,True)
        s=sum(1<<e for e,w in enumerate(wt) if w%2)
        assert x==556140841 and miss==[1023] and sum(wt[:10])==t
        assert (len(U),len(V),len(split))==(9,10,9)
        assert all(not parity(s,z) for z in split.values()) and parity(s,x^1023)
    for label,wt in [(48,G48),(36,G36)]:
        E,L=make(wt)
        g=Graph(E)
        assert g.n==label
        w=[w for i,j,w in E]
        red=sum(1<<e for e,c in enumerate(w) if c)
        print('n,edges,red IDs',g.n,len(E),list(ids(red)))
        t=g.n//4
        for ties in [False,True]:
            x,miss,U,V,split,p,stats=g.run(w,t,ties)
            assert miss==[image(1023,L)] and x==image(556140841,L)
            assert (len(U),len(V),len(split))==(9,10,9)
            s=red if label==48 else sum(1<<L[e][0] for e in P)
            print('expected separator',list(ids(s)),parity(s,x),parity(s,miss[0]))
            assert all(not parity(s,z) for z in split.values()) and parity(s,x^miss[0])
