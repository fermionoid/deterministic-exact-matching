"""Search a temporal single-token transfer model. Each transfer is a DAG layer."""
from random import Random
from itertools import combinations
from functools import lru_cache
from collections import Counter
from sys import argv

def reaches(m,E,p):
    T=[1<<j for j in range(m)]
    for a,b in E:
        T[b] |= T[a]
    return all(T[y]>>i & 1 for i,y in enumerate(p))

@lru_cache(None)
def make(m,k):
    return [sum(1<<j for j in A) for A in combinations(range(m),k)]
@lru_cache(None)
def shifts(m,k,a,b):
    return [(x,x^(1<<a)^(1<<b)) for x in make(m,k) if (x>>a&1) and not (x>>b&1)]

def run(m,k,E,p):
    T=[0]*(1<<m)
    for j,x in enumerate(make(m,k)):
        T[x]=1<<j
    for a,b in E:
        for x,y in shifts(m,k,a,b):
            T[y]|=T[x]
    wins=0
    for j,x in enumerate(make(m,k)):
        y=sum((1<<p[i]) for i in range(m) if x>>i&1)
        wins += T[y]>>j&1
    return wins

def minimal(m,E,p,R):
    order=list(range(len(E)))
    R.shuffle(order)
    for i in order:
        if len(E)<=m:break
        temp=E[:i]+E[i+1:]
        if reaches(m,temp,p):
            E=temp
            for j,v in enumerate(order):
                if v>i: order[j]=v-1
    assert reaches(m,E,p)
    return E

def init(m,p,R):
    E=[]
    while not reaches(m,E,p):
        a,b=R.sample(range(m),2)
        E.append((a,b))
    return minimal(m,E,p,R)

def search(m,k,trials):
    R=Random(7500+10*m+k)
    best=999999
    for i in range(trials):
        p=list(range(1,m))+[0]
        if i%2:
            R.shuffle(p)
        E=init(m,p,R)
        z=run(m,k,E,p)
        if z<best:
            best=z
            print(m,k,i,best,p,E,flush=True)
        if not z:return
if __name__=='__main__':
    search(*map(int,argv[1:]))
