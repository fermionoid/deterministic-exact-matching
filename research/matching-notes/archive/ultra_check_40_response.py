"""Independent direct check for small rank-two interface packets, without elimination in L."""
from ultra_check_40_rank2 import *
def trees(n):
    if n==1:
        yield ()
    elif n==2:
        yield ((0,1),)
    else:
        for W in product(range(n),repeat=n-2):
            degree=[1+W.count(i) for i in range(n)]
            edges=[]
            for v in W:
                u=degree.index(1)
                edges.append((u,v))
                degree[u]-=1;degree[v]-=1
            edges.append(tuple(i for i,d in enumerate(degree) if d))
            yield tuple(edges)

def response(E,labels):
    def go(i,parent):
        H=atom(labels[i])
        for a,b in E:
            if i in (a,b) and a+b-i!=parent:H=merge(H,go(a+b-i,i))
        return H
    H=go(0,-1)
    assert H[:2]==(0,14)
    expect=unpack(compress(H[2]))
    n=len(labels);actual=set()
    for C in product((1,2,3),repeat=n):
        q=0;parity=[0]*n
        for i,j in E:
            if C[i]!=C[j]:parity[i]^=1;parity[j]^=1
        for x,t in zip(C,labels):
            if t&1:q^=x
            if t&2:q^=x<<2
        if q==0:continue
        for p in range(1,16):
            cols=[0,p&3,p>>2,(p&3)^(p>>2)]
            if all(parity[i]==det(C[i],cols[t]) for i,t in enumerate(labels)):
                actual.add((p,q))
    assert expect==actual
def main():
    import random
    R=random.Random(4091)
    for n in range(3,8):
        E=list(trees(n))
        for j in range(15):
            while True:
                labels=[R.randrange(4) for i in range(n-1)]
                a=0
                for t in labels:a^=t
                labels.append(a)
                if len(set(labels)-{0})>1:break
            response(R.choice(E),labels)
        print('direct response',n,'passed')
if __name__=='__main__':main()
