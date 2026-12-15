"""Arc-by-arc construction. Verification via vertex-split flows; no spectrum formula used by flow."""
from itertools import combinations
from collections import deque, Counter

def construct(m,h):
    assert m>=2*h>=2
    S=list(range(m))
    a=[m+i for i in range(h)]
    v=[m+h+i for i in range(m-h)]
    b=[2*m+i for i in range(h)]
    T=[2*m+h+i for i in range(m)]
    E=list(zip(S,a+v))+list(zip(v,v[1:]))+list(zip(a,b))
    E.extend((x,v[0]) for x in a)
    E.extend((v[-1],x) for x in b)
    E.extend(zip(v+b,T))
    assert all(i<j for i,j in E)
    assert len(set(E))==len(E)
    return 3*m+h,E,S,T

def flow(data,I):
    n,E,S,T=data
    src=2*n
    snk=src+1
    A=[set() for _ in range(snk+1)]
    for i in range(n):
        A[2*i].add(2*i+1)
    for i,j in E:
        A[2*i+1].add(2*j)
    for i in I:
        A[src].add(2*S[i])
        A[2*T[i]+1].add(snk)
    f=0
    while True:
        pred={src:None}
        q=deque([src])
        while q and snk not in pred:
            i=q.popleft()
            for j in A[i]:
                if j not in pred:
                    pred[j]=i
                    q.append(j)
        if snk not in pred:
            return f
        j=snk
        while j!=src:
            i=pred[j]
            A[i].remove(j)
            A[j].add(i)
            j=i
        f+=1

def all_windows(m,h,I):
    x=[int(i in I) for i in range(m)]
    lo=min(sum(x[j:j+h]) for j in range(m-h+1))
    hi=max(sum(x[j:j+h+1]) for j in range(m-h))
    if hi-lo>1:
        return False
    # Bypass j matches s_j and t_{m-h+j}.
    count=sum(x[j]*x[m-h+j] for j in range(h))
    return hi<=1+min(count,lo)

def exhaustive(m,h):
    data=construct(m,h)
    spectrum=Counter()
    for k in range(m+1):
        for I in combinations(range(m),k):
            yes=flow(data,I)==k
            assert yes==all_windows(m,h,I),(m,h,I,yes)
            if yes:
                spectrum[k]+=1
    assert spectrum[1]==m and spectrum[m]==1
    print(m,h,data[0],len(data[1]),[spectrum[k] for k in range(m+1)])
    return spectrum

if __name__=='__main__':
    for h in (1,2,3,4,5,6):
        values=exhaustive(12,h)
        if h==2:
            assert values[5]==0
    n,E,S,T=construct(12,2)
    print('sources',S,'targets',T,'arcs',E)
    for h in (2,3,4,5,10,20):
        m=2*h*(h+1)
        k=2*h+1
        G=construct(m,h)
        assert flow(G,range(m))==m and flow(G,[0])==1
        assert m//h>k and m//(h+1)<k
        print('family',m,h,k)
