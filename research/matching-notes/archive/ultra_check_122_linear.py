"""Linear-size counterexamples. No project imports."""
from itertools import combinations
from collections import deque,Counter
from math import comb

def instance(d):
    assert d>=3 and d%2
    N=5*d
    e=lambda i:2*(i%N)
    o=lambda i:2*(i%N)+1
    a=[];b=[];Q=set()
    for j in range(d):
        i=5*j
        Q.update([e(i),o(i)])
        if j%2: a.extend([e(i+1),o(i),e(i),o(i-1)])
        else: a.extend([e(i),o(i),e(i+1),o(i-1)])
        a.extend([e(i+2),o(i+1),e(i+3),o(i+2),e(i+4),o(i+3)])
    for i in range(N):
        b.extend((e(i+4),o(i)))
    for L,u,v in [(a,e(N-2),o(N-3)),(b,e(N-1),o(N-5))]:
        j=L.index(u)
        assert L[j+1]==v
        L.insert(j+1,2*N)
    assert sorted(a)==sorted(b)==list(range(2*N+1))
    return (a,b),Q

def orders(C):
    return [[L[2*i%len(L)] for i in range(len(L))] for L in C]

def windows(C):
    return [set((W+W)[i:i+len(W)//2]) for W in orders(C) for i in range(len(W))]

def verify_cycles(d,C,Q):
    # Shortest directed closed walks in the alternating-state graph, no step formula.
    D=len(C[0])
    out=[[] for _ in range(2*D)]
    for c,L in enumerate(C):
        for i,v in enumerate(L):
            for u in (L[i-1],L[(i+1)%D]):
                out[2*v+c].append(2*u+1-c)
    for start in range(2*D):
        stack=deque([start])
        dist={start:0}
        best=None
        while stack and best is None:
            z=stack.popleft()
            for w in out[z]:
                if w==start:
                    best=dist[z]+1
                    break
                if w not in dist and dist[z]+1<2*d:
                    dist[w]=dist[z]+1
                    stack.append(w)
        assert best==(2*d if start//2 in Q else None),(start,best)
    assert all(len([w for w in out[2*u+j] if w//2 in Q])==1 for u in Q for j in (0,1))

def decompose(C,p):
    mates=[]
    for L in C:
        j=L.index(p)
        T=L[j+1:]+L[:j]
        mates.append({x:y for u,v in zip(T[::2],T[1::2]) for x,y in ((u,v),(v,u))})
    seen=set()
    cycles=[]
    for u in sorted(mates[0]):
        if u in seen:continue
        block=[]
        v=u
        while v not in seen:
            seen.add(v)
            block.append(v)
            v=mates[(len(block)-1)%2][v]
        assert v==u and not len(block)%2
        cycles.append(block)
    assert len(seen)==len(C[0])-1 and p not in seen
    return mates,cycles

def mixed(M,S):
    return sum(M[u] not in S for u in S if u in M)

def best_per_p(d,C,Q,p,enumerate_sets=False):
    M,H=decompose(C,p)
    k=2*d-1
    assert mixed(M[0],Q)>=d-1
    best=k+1
    count=0
    for j,B in enumerate(H):
        # Full cycles except the one carrying the final odd interval.
        opt={0:(0,1)}
        full=[set()]
        for z,A in enumerate(H):
            if z==j: continue
            h=len(A)
            extra=len(set(A)-Q)
            for i,(val,num) in sorted(opt.items(),reverse=True):
                if i+h>=k: continue
                old,ways=opt.get(i+h,(k+1,0))
                opt[i+h]=(min(old,val+extra),ways+num)
            if enumerate_sets:
                full.extend([S|set(A) for S in full if len(S)+h<k])
        offsets=[0]
        for v in B+B:
            offsets.append(offsets[-1]+(v not in Q))
        for i,(val,num) in opt.items():
            r=k-i
            if r>=len(B): continue
            assert r>0 and r%2
            loss=min(offsets[z+r]-offsets[z] for z in range(len(B)))
            best=min(best,val+loss)
            count+=len(B)*num
        if enumerate_sets:
            for W in full:
                rem=k-len(W)
                if rem>=len(B):continue
                for z in range(len(B)):
                    S=W|set((B+B)[z:z+rem])
                    assert all(mixed(m,S)==1 for m in M)
                    assert len(S)==k and p not in S
                    assert len(S-Q)>=(d-3)//2
                    assert all(len(V&S)<=d for V in windows(C))
    assert (d-3)//2<=best<=k
    return best,count,mixed(M[0],Q),len(H)

def solve(d):
    C,Q=instance(d)
    D=len(C[0])
    W=windows(C)
    assert all(len(V&Q)<=d for V in W)
    assert all(C[i]==[L[(D+1)//2*j%D] for j in range(D)] for i,L in enumerate(orders(C)))
    assert not ({frozenset((x,C[0][j-1])) for j,x in enumerate(C[0])}&
                {frozenset((x,C[1][j-1])) for j,x in enumerate(C[1])})
    verify_cycles(d,C,Q)
    if d==3:
        masks=[sum(1<<i for i in S) for S in W]
        good=[]
        for J in combinations(range(D),2*d):
            z=sum(1<<i for i in J)
            if all((z&v).bit_count()<=d for v in masks):
                good.append(set(J))
        assert good==[Q]
        print('direct window checks',comb(D,2*d),'unique',sorted(Q))
        print('two input orders',*orders(C))
    summary=[best_per_p(d,C,Q,p,d<=5) for p in range(D)]
    losses,counts,mixed_counts,components=zip(*summary)
    print('d,D,bound,min_loss,min_mixed,max_circuits,pinned_sets',
          d,D,(d-3)//2,min(losses),min(mixed_counts),max(components),sum(counts))
    return min(losses)

if __name__=='__main__':
    for d in (3,5,7,9,11,13,15,17,21,25,31,41,51,71,101):
        solve(d)

