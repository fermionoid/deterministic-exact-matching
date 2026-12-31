"""Test a family of interacting alternating replacements against parity optimality."""
from grid_obstruction_mip import *

def external(n,d=2,kind=0,phase=0):
    # X-pairs on the rim followed by one or several common X-pairs.
    # Each local shortcut removes Y_i, X_{i+d}, and the internal X pairs.
    assert n%4==0
    r=1 if kind==0 else n//2
    E=cycle(n,r)
    H={}
    def edge(a,b):
        key=tuple(sorted((a,b)))
        if key not in H:
            H[key]=len(E)
            E.append((a,b,0))
        return 1<<H[key]
    options=[]
    for i in range(n):
        k=(i+d)%n
        R=1<<k
        p0=2*((i+1)%n);p1=2*k
        q0=2*i+1;q1=2*k+1
        if i%2:
            R|=edge(p0,p1)
            p0,p1=q0,q1
        else:
            R|=edge(q0,q1)
        if kind==0:
            rord=[0]
        elif i%2:
            rord=[i//2,(i//2+1)%r]
            if kind==2:rord.reverse()
        else:rord=[i//2]
        x=p0
        for z in rord:
            R|=1<<(n+z)
            g=2*(n+z)+((i//2)%2 ^ (phase if i%2 else 0))
            R|=edge(x,g)
            x=g^1
        R|=edge(x,p1)
        options.append(R)
    return E,options

def find(n,d=2,kind=0,phase=0,seconds=10):
    E,ops=external(n,d,kind,phase)
    N=max(max(a,b) for a,b,c in E)+1
    A=Model(n,E,'A',seconds)
    m=N//2
    print('search',n,d,kind,phase,len(E),A.cols,flush=True)
    for i,z in enumerate(ops):
        c=(z>>A.off)<<1
        b=A.single[c]
        p=int(i==n-1)
        A.h.changeColBounds(b,p,p)
        D={A.costs[j]:1 for j in members(z) if j>=A.off}
        if p:D[A.scale]=-1
        A.h.addRow(-hp.kHighsInf,-1,len(D),list(D),list(D.values()))
    print('result',A.run(),flush=True)

if __name__=='__main__':
    for n in (4,8):
        for d in range(2,n-1):
            for k in [0,1,2]:
                for p in [0,1]:find(n,d,k,p)
