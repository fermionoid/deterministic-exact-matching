"""Compare the literal all-pairs update against the common-hole pruning in the implementation."""
from ultra_check_23_cases import *


def trial(G):
    if G.x is None:return
    D={(h,G.label(z)):z for h,z in G.base.items() if h and z is not None}
    prev={}
    for t in range(1,G.n+1):
        new=D.copy()
        added={}
        by=[(k,z) for k,z in D.items() if prev.get(k)!=z]
        S={z:G.support(z^G.x) for z in D.values()}
        def offer(z):
            v=G.full^G.support(z)
            if count(v)!=2:return
            k=(v,G.label(z))
            if k not in new or G.key(z)<G.key(new[k]):new[k]=z
        for (u,p),r in by:
            for (v,q),s in D.items():
                if r==s or (r>s and prev.get((v,q))!=s):continue
                if not S[r]&S[s]:
                    R=r^s^G.x
                    for e,(a,b,_,_) in enumerate(G.E):
                        if pair(a,b)&(u|v)==pair(a,b):offer(R|1<<e)
                else:
                    if u&v and t==1:continue
                    for C in G.comps(r^s):
                        b=G.support(C)&(u^v)
                        if count(u^b)!=2:continue
                        for z in [r^C,s^C]:
                            if z==r or z==s:continue
                            if u&v:
                                h=G.full^G.support(z)
                                k=h,G.label(z)
                                if k not in added or G.key(z)<G.key(added[k][0]):added[k]=(z,r,s,C)
                            else:offer(z)
        for k,(z,r,s,c) in added.items():
            if k not in new or G.key(z)<G.key(new[k]):
                assert z in G.all[k[0]]
                return t,k,z,r,s,c,new.get(k)
        if new==D:break
        prev=D;D=new


if __name__=='__main__':
    rng=Random(234)
    for n,trials in [(6,2400),(8,1200),(10,600)]:
        for it in range(trials):
            E=[(x,y,rng.randrange(-3,4),rng.randrange(2)) for x,y in twos(n) if y==x+1 and x%2==0 or rng.random()<.38]
            for _ in range(rng.randrange(2)):
                x,y,w,p=rng.choice(E);E.append((x,y,w+1,1-p))
            G=Check(n,E)
            res=trial(G)
            if res:
                print('changed round',n,it,E,res)
                print('different finals',G.reference(True)!=G.reference(False))
                print('actual',G.implementation(trace=True)==G.reference(True))
                break
        else:print('no detected round difference',n,trials)
