"""Barriers made from short and long same-shore links of a Hamiltonian cycle."""
from atlas_grid import *
from grid_cycle import cycle

def sample(k,enable=0):
    n=4*k
    E=cycle(n)
    sig=1<<(2*n-1)
    for z in range(k):
        for a,b,s in [(0,1,0),(1,4,0),(2,3,1),(3,6,1)]:
            i=z*4+a;j=z*4+b
            p=s^(j//n)
            sig|=p<<len(E)
            E.append((2*i+s,2*(j%n)+s,(-40 if j-i==1 else 10)))
    if enable:
        for i in range(2*n):
            j=(i+2)%(2*n)
            if not any(set((a,b))=={i,j} for a,b,w in E):E.append((i,j,1000))
    return 2*n,E,sig

def rev(k,enable=0,labels=1):
    _,E,sig=sample(k,enable)
    n=4*k
    for j in range(n):E[n+j]=(E[n+j][0],E[n+j][1],1)
    for z in range(k):
        i=4*z+1
        j=(i-4)%n
        sig|=int(j>i)<<len(E)
        E.append((2*i+1,2*j,labels))
    return 2*n,E,sig

if __name__=='__main__':
    for k in [2,3,4,5]:
        A=Atlas(*sample(k))
        show(A)
        print(A.true[0],flush=True)


def dense(k,K=100,neg=400,enable=False,both=True,band=None):
    n=4*k
    E=cycle(n)
    sig=1<<(2*n-1)
    for j in range(n):E[n+j]=(E[n+j][0],E[n+j][1],1)
    def add(i,j,c,s):
        nonlocal sig
        if s is None:
            add(i,j,c,0)
            add(i,j,c,1)
        else:
            if s:sig|=1<<len(E)
            E.append((i,j,c))
    for z in range(k):
        i=4*z+1
        j=(i-4)%n
        add(2*i+1,2*j,5,int(j>i))
    for j in range(2):
        for a,b in combinations(range(n),2):
            i=2*a+j
            h=2*b+j
            w=(2*j)
            if a%4==w and b==a+1:add(i,h,-neg,None if both else j)
            elif (a%4==(3 if j==0 else 0)) or (b%4==(3 if j==0 else 0)):
                if enable:add(i,h,neg*n,None)
            elif band is None or min(b-a,n-(b-a))<=band:add(i,h,K,None)
    return 2*n,E,sig

def trace_full(A,M,base):
    while M:
        U=A.V
        for i in members(M):U^=A.supp[i]
        print(list(members(U)),A.w(M),A.p(M),[A.E[j] for j in members(M) if j>=base],flush=True)
        if M not in A.prev:break
        M=A.prev[M][-1]

