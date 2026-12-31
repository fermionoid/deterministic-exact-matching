"""Original subdivided trap, no projection. For k=0,1 deletion of one vertex is infeasible."""
from collections import Counter
from itertools import product

def data(k,equal=False):
    q=k+1;B=2*q+1;v=24*q
    a=[B]*v+[B+1 if j%(2*q)<q else 0 for j in range(4*q)]
    path=[];m=0
    for j,w in enumerate(a):
        if equal and j>=v:w=B+1
        path.append([sum(1<<(m+r) for r in range(j,2*w+1,2)) for j in (0,1)])
        m+=2*w+1
    M=[];red=[]
    for z in range(2):
        for mask in range(1<<(2*q)):
            L=set(range(z,v,2))
            for t in range(2*q):
                if mask>>t&1:
                    j=2*q*z+t
                    h=6*j+z
                    L-={h,h+2};L|={h+1,v+j}
            M.append(sum(H[int(i not in L)] for i,H in enumerate(path)))
            red.append(sum(a[i] for i in L))
    assert len(M)==len(set(M))
    G=Counter()
    def put(ids):
        if not ids:return
        for f in (min,max):
            t=f(red[i] for i in ids)
            G[tuple(i for i in ids if red[i]==t)]+=1
    put(list(range(len(M))))
    if k==1:
        for j in range(m):
            for fixed in range(2):
                put([i for i,T in enumerate(M) if (T>>j)&1==fixed])
    assert k in (0,1)
    return m,M,red,G

def check(k,equal=False):
    m,M,red,G=data(k,equal)
    mid=[i for i,x in enumerate(red) if x==12*(k+1)*(2*k+3)]
    assert len(mid)==2
    W=[[(A&B).bit_count() for A in M] for B in M]
    print('k',k,'equal',equal,'m',m,'s',sum(G.values()),'families',G)
    hits=0
    for choice in product(*G):
        score=[sum(G[L]*row[x] for L,x in zip(G,choice)) for row in W]
        margins=[score[x]-score[y] for L,x in zip(G,choice) for y in L if y!=x]
        print('choices',[x for L,x in zip(G,choice) if len(L)>1],
              'target scores',score[mid[0]],score[mid[1]],'margins',margins)
        if min(margins)>0 and score[mid[0]]==score[mid[1]]:hits+=1
    assert hits==(2 if k==0 or equal else 0)

if __name__=='__main__':
    check(0)
    check(1)
    check(1,True)
