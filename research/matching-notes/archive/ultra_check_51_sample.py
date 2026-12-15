"""Target mixed t with a feasible same-t pair. Not an exhaustive test."""
import random,sys
import ultra_check_51_price as lp
from ultra_check_51_joint import first,second,allowed,ok
from ultra_check_51_routes import a,b,test
def make(i,k,T):
    w,l=T
    def pm(paths):
        u=[-1]*(6+2*k)
        for x,y,r in paths:
            for v,t in zip([x]+[z^1 for z in r],list(r)+[y]):
                assert v!=t and u[v]==u[t]==-1
                u[v]=t;u[t]=v
        for v in range(6,6+2*k):
            if u[v]<0:u[v]=v^1
        return tuple(u)
    P=(a(i+1),a(i+2),w[:l]);Q=(b(i+1),b(i+2),w[l:])
    return pm([P]),pm([Q]),pm([P,Q]),w,l
def run(target):
    rng=random.Random(510031)
    base={}
    for k in (3,4,5):
        base[k]=[(r,s) for r in first(k) if len(r[0])==k for s in second(k)
                 if len(s[0])==k and allowed(r,s,True,0)]
    count={}
    seen=set()
    trial=0
    while len(seen)<target and trial<5000000:
        trial+=1
        h=rng.choice((3,4,5,5))
        k=rng.choice((max(h,5),6,7,8))
        T,R=rng.choice(base[h])
        w=[list(T[0]),list(R[0])]
        l=[T[1],R[1]]
        for j in range(h,k):
            i=rng.randrange(2);s=rng.randint(0,len(w[i]))
            w[i].insert(s,6+2*j+rng.randrange(2))
            if s<l[i] or (s==l[i] and rng.randrange(2)):l[i]+=1
        t=make(2,k,(tuple(w[0]),l[0]));r=make(0,k,(tuple(w[1]),l[1]))
        z=list(range(h,k))+rng.sample(range(h),rng.randint(0,h))
        rng.shuffle(z)
        s=make(1,k,(tuple(6+2*i+rng.randrange(2) for i in z),rng.randint(0,len(z))))
        if not test(0,1,r,s,False) or not test(1,2,s,t,False):continue
        key=(r[3:],s[3:],t[3:])
        if key in seen:continue
        seen.add(key);count[k]=count.get(k,0)+1
        data=lp.graph((r,s,t),False)
        res=lp.price(*data)
        if res:
            print('FOUND',key,data,res,flush=True)
            return
        if len(seen)%250==0:print(trial,count,flush=True)
    print('no counterexample',len(seen),count)
if __name__=='__main__':
    if '--native' in sys.argv:lp.accelerate()
    run(int(sys.argv[1]))
