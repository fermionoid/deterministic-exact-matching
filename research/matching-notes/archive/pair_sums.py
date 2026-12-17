"""Check the six-point simultaneous spanning pairs problem."""
from itertools import combinations
from side_pair import pm
def d(a,b):return a[0]*b[1]-a[1]*b[0]
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def triple(W):
    return sum(1<<i for i,((a,b),(c,e),_) in enumerate(pm(6)) if d(add(W[a],W[b]),add(W[c],W[e])))
def invert(C,T):
    return triple([tuple(C[p][i] for p in T) for i in range(6)])
def test():
    from itertools import product
    from collections import Counter
    H={}
    for t in product((-1,0,1),repeat=5):
        if not any(t):continue
        for s in product((-1,0,1),repeat=5):
            a=[*zip(t,s),(-sum(t),-sum(s))]
            k=triple(a)
            if k:H[k]=a
    Z=[]
    for v in sorted(H,key=lambda x:bin(x).count("1")):
        if not any(v&w==w for w in Z):Z.append(v)
    print(len(H),len(Z),Counter(bin(z).count('1') for z in Z))
    for i,x in enumerate(Z):
        for y in Z[:i]:
            if x&y==0:print("fail",x,y,H[x],H[y]);return
    print("OK")
if __name__=="__main__":test()
