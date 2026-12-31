"""Generate contact patterns and enforce the mandatory two-track switches."""
from itertools import product,permutations,combinations
from collections import Counter
from random import Random
from sys import argv
V=range(4)
def cross(a,b):
    shared=set(abs(j) for j in a)&set(abs(j) for j in b)
    E={}
    for i,track in enumerate((a,b)):
        last='L'+str(i)
        for v in track:
            if abs(v) not in shared:continue
            E.setdefault(last,[]).append(v)
            E.setdefault(v,[]).append(last)
            last=-v
        E.setdefault(last,[]).append('R'+str(i))
        E.setdefault('R'+str(i),[]).append(last)
    x='L0'
    while x!='L1' and x!='R1' and x!='R0':
        y=E[x].pop()
        E[y].remove(x)
        x=y
    return x=='R1'

def canon(T):
    def present(r,s):
        ids={}
        res=[]
        for i in V:
            row=[]
            for v in T[(r+s*i)%4][::s]:
                if not abs(v) in ids:ids[abs(v)]=(len(ids)+1)*(1 if v>0 else -1)
                row.append(ids[abs(v)]*(1 if v>0 else -1))
            res.append(tuple(row))
        return tuple(res)
    return min(present(r,s) for r in V for s in [1,-1])

def patterns(H):
    W=[[] for _ in V]
    for i in V:
        on=[(j+1,) if min(a)==i else (j+1,-1-j) for j,a in enumerate(H) if i in a]
        for P in product(*on):W[i].extend(permutations(P))
    def run(T):
        i=len(T)
        if i==4:
            yield T
            return
        for A in W[i]:
            if all(cross(B,A) for B in T):
                yield from run(T+(A,))
    for T in run(()):yield canon(T)

def Hs():
    yield list(combinations(V,3))
    yield list(combinations(V,2))
    yield [(0,1,2,3)] + [(0,1),(2,3)]
    yield [(0,1,2,3)] + [(0,1),(1,2),(2,0)]
    yield [(0,1,2),(0,1),(0,3),(1,3),(2,3)]
    yield [(0,1,2),(0,2),(0,3),(1,3),(2,3)]
    yield [(0,1,2,3),(0,1,2,3),(0,1,2,3)]
    yield [(0,1,2),(0,1,3),(2,3),(0,2),(1,3)]
    yield [(0,1,2),(0,1,3),(2,3),(0,2),(0,3)]
    yield [(0,1,2,3),(0,1,2),(0,1,3),(2,3)]

def encode(T):
    return ' '.join(''.join(chr(64+x) if x>0 else chr(96-x) for x in row) for row in T)
if __name__=='__main__':
    for i,H in enumerate(Hs()):
        T=sorted(set(patterns(H)))
        print(i,len(T),flush=True)
        with open('ultra_check_152_fam%d.txt'%i,'w') as f:
            for t in T: print(encode(t),file=f)
