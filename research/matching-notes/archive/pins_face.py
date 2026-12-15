"""Is membership in the smallest face containing one parity forced by two edges?"""
from itertools import combinations
from paired_minors_search import Case
from random import Random
from collections import Counter

def bits(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a^=b

def pop(b):return bin(b).count('1')

def markings(H):
    D=[]
    for e in range(len(H.E)):
        u=sum(1<<j for j,(_,x) in enumerate(H.pm) if x>>e&1)
        D.append(u)
    return D

def anomalies(H,mode=0,limit=17):
    """Mode 0 pins at M to force F; 1 pins in some target; 2 pins to force parity itself."""
    if not H.pm:return
    D=markings(H)
    B={}
    for e,x in enumerate(D):
        y=1<<e
        while x and x.bit_length() in B:
            z,u=B[x.bit_length()]
            x^=z;y^=u
        if x:B[x.bit_length()]=(x,y)
    if len(B)>limit or len(B)<2:return
    vals=list(B.values())
    F=(1<<len(H.pm))-1
    cov={}
    for e,f in combinations(range(len(D)),2):
        z=D[e]&D[f]
        if z:cov[z]=e,f
    if not cov:return
    union=set(cov)
    S,P=0,0
    for i in range(1,1<<len(B)):
        a,b=vals[(i&-i).bit_length()-1]
        S^=a;P^=b
        if S==F:continue
        pins=[j for j,Z in enumerate(D) if not S&~Z and Z!=F]
        if mode!=2 and len(pins)<=2 or not pins:continue
        W=F
        for j in pins:W&=D[j]
        if mode==2:W=S
        good=0
        for Z in union:
            if not Z&~W:good|=Z
            if mode==1 and good&S:break
        if (mode==0 and S&~good or mode and not good&S):
            yield S,P,pins,S&~good

def randomg(n,d,rng,which=0):
    H=[(2*i,2*i+1,0) for i in range(n//2)]
    if which==0:
        a=[(i,j,0) for i,j in combinations(range(n),2) if (i,j,0) not in H]
    elif which==1:
        a=[(i,j,0) for i in range(0,n,2) for j in range(1,n,2) if i+1!=j]
    elif which==2:
        a=[(i,i+1,0) for i in range(n-1) if i%2]
        while len(a)<d:
            i,j=sorted(rng.sample(range(n),2))
            if (i,j,0) not in H+a:a.append((i,j,0))
    elif which==3:
        y=list(range(n));rng.shuffle(y)
        a=[(x,y[(i+1)%n],0) for i,x in enumerate(y)]
    return Case(n,H+rng.sample(a,min(len(a),d)))
def test(n,d,k,mode=0,which=0,seed=305):
    rng=Random(seed)
    for i in range(k):
        G=randomg(n,d,rng,which)
        a=next(anomalies(G,mode),None)
        if a:
            print('counter',n,d,which,i,G.E,a,len(G.pm),flush=True)
            return G,a
    print('pass',n,d,k,which,mode,flush=True)
if __name__=='__main__':
    import sys
    mode=int(sys.argv[1])
    for n in [8,10,12,14,16,20]:
        for which in (0,1,3):
            if test(n,n-1,180,mode,which):break
