"""Enumerate binary switches and their signed versions on small bipartite factorizations."""
from itertools import permutations

def one(p):
    i=0
    for t in range(len(p)):
        i=p[i]
        if i==0:return t+1==len(p)
    return False

def good(m):
    for p in permutations(range(m)):
        if any(j==i or j==(i-1)%m for i,j in enumerate(p)): continue
        if one(p) and one([(i+1)%m for i in p]): yield p

def solutions(p):
    n=len(p)
    word=[None]*(2*n)
    for i,j in enumerate(p):
        word[2*i]=i
        word[2*j+1]=i
    yield 0,(),()
    for x in range(1,1<<n):
        a=[]; b=[]
        phase=0
        for i,j in enumerate(word):
            if x>>j&1:
                L=a if (phase==i%2) else b
                if i%2==0:L.append(j)
                elif j not in L and 2*j<i:break
                phase^=1
        else:
            y=[i for i,j in enumerate(word) if x>>j&1]
            if any((word[t] in a)!=((j+t)%2==0) for j,t in enumerate(y)): continue
            if len(a)<len(b):a,b=b,a
            yield len(a)-len(b),tuple(a),tuple(b)

def check():
    for m in range(3,12,2):
        ct=0
        for p in good(m):
            ct+=1
            R=list(solutions(p))
            T={i for i,a,b in R if not b}
            S={i for i,a,b in R}
            if S-T:
                print('fail',m,p, sorted(T),next((i,a,b) for i,a,b in R if i not in T))
                return
        print('all passed',m,ct)

if __name__=='__main__':check()
