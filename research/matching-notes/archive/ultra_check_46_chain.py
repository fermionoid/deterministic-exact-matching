from ultra_check_46_switch import *
from random import Random
def centers(k):
    out=[]
    for D in shapes(k):
        R=exc(D)
        for v in range(k):
            T=[x+y-v for x,y in R if v in (x,y)]
            for u,w in combinations(T,2):out.append((D,u,v,w))
    return out
def add(g,A,t,series):
    A[t]=g.path(g.D[t],series)
def run(k,s):
    H=centers(k)
    print('centers',k,len(H),flush=True)
    for D,u,v,w in H:
        # Initial collision u-v, revised v-w.
        for d,e in product((1,-1),repeat=2):
            for h in (0,1,2,3,4,5,6):
                g=G(D)
                A=[g.choice(m) if m not in (u,v,w) else 0 for m in range(k)]
                r=[1];q=[d];l=[2];a=[1];b=[2*e]
                if h==1:r+=[2];a+=[2]
                if h==2:r+=[-2];a+=[-2]
                if h==3:l+=[1]
                if h==4:l+=[-1]
                if h==5:q+=[3];b+=[3]
                if h==6:q+=[3];b+=[-3]
                if set(map(abs,a))&set(map(abs,b)):continue
                if set(map(abs,l))&set(map(abs,q)):continue
                for t,y in [(u,r),(v,q),(w,l)]:add(g,A,t,y)
                g.run(A,[((u,v),[g.path(D[u],a),g.path(D[v],b)])],s)
def randomwalks(k,s,rng,it):
    H=centers(k)
    for z in range(it):
        D,u,v,w=rng.choice(H)
        A=[[],[1],[2],[1,2],[1,-2],[2,1],[2,-1],[-1,2],[-2,1],[-1],[-2],[-1,-2],[-2,-1]]
        L=[1,2]
        def rand(required,allowed):
            return rng.choice([t for t in A if set(required)<=set(map(abs,t))<=set(allowed)])
        g=G(D)
        base=[g.choice(i) if i not in (u,v,w) else 0 for i in range(k)]
        a=rand([1],L);b=rand([1],L)
        q=rand([2],L);r=rand([2],L)
        c=rand([],set(L)-set(map(abs,r)))
        for t,y in [(u,a),(v,b),(w,q)]:add(g,base,t,y)
        repairs=[((u,v),[g.path(D[u],c),g.path(D[v],r)])]
        if set(map(abs,b))&set(map(abs,q)):
            f=rand([1],L);h=rand([],set(L)-set(map(abs,f)))
            repairs.append(((v,w),[g.path(D[v],f),g.path(D[w],h)]))
        g.run(base,repairs,s)
if __name__=='__main__':
    s=Counter();rng=Random(4645)
    for k in (6,7):
        run(k,s)
        print('short',k,s,flush=True)
    randomwalks(6,s,rng,900)
    print('long',s,flush=True)
