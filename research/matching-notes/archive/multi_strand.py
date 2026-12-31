"""Homogeneous arrangements of boundedly many visits to each partner."""
from itertools import combinations, permutations, product
from collections import Counter

# sequence of moves (signed integers +/- (h+1) for encountering a higher/lower label, order of partners)
def arrangements(d):
    moves=list(range(1,d+1))+list(range(-d,0))
    for t in permutations(moves[1:]):
        seq=(1,)+t
        if tuple(j for j in seq if j>0)!=tuple(range(1,d+1)):continue
        for od in product((False,True),repeat=2*d-1):
            for same in product((False,True),repeat=d):
                yield seq,(False,)+od,same

def d2():
    for a,b in product((False,True),repeat=2):
        U=[(1,2)] if a else [(1,),(2,)]
        V=[(-1,-2)] if b else [(-1,),(-2,)]
        for t in permutations(U[1:]+V):
            seq=(U[0],)+t
            for inv in [False,True] if b else [False]:
                if inv:seq=tuple(tuple(reversed(w))for w in seq)
                seq=tuple(tuple(reversed(w)) if inv and w[0]>0 else w for w in seq)
                for od in product((False,True),repeat=len(seq)-1):
                    for same in product((False,True),repeat=2):
                        yield seq,(False,)+od,same


def link_data(n,A):
    # ports (i<j,h,p) encoded p=0 prefix of i. same[h]=1 when j's prefix is SAME as i prefix.
    seq,ordr,same=A
    d=len(same)
    pairs=list(combinations(range(n),2))
    pos={p:k for k,p in enumerate(pairs)}
    adj={}
    E=[]
    for i in range(n):
        arm=[]
        # prefix and suffix arms, plus cumulative LABEL mask, one wrap per strand
        for group,rv in zip(seq,ordr):
            if type(group)==int:group=(group,)
            for j in sorted((range(i) if group[0]<0 else range(i+1,n)),reverse=rv):
              for mv in group:
                h=abs(mv)-1
                f=pos[tuple(sorted((i,j)))]*d+h
                flip=mv<0 and not same[h]
                a,b=2*f+flip,2*f+1-flip
                tag=(1<<(h+1)) if mv<0 else 0
                arm.append((a,b,tag))
        # each unused move along same Y pair may have own label? normalized both endpoints Y=0, prefix tag chosen by toggling both labels with common vertex potential. 
        e=[]
        for k,(a,b,tag) in enumerate(arm):
            w,_,p=arm[(k+1)%len(arm)]
            e.append((b,w,tag^p^(k==len(arm)-1)))
        E.append(e)
        for u,v,s in e:
            adj.setdefault(u,[]).append((v,s))
            adj.setdefault(v,[]).append((u,s))
    assert all(len(row)==2 for row in adj.values())
    return E,adj

def pred(n,A):
    E,adj=link_data(n,A)
    seen=set()
    odd=0
    sig=[]
    for x in adj:
        if x in seen:continue
        a=x
        k=0
        p=[0,0]
        v=None
        while a not in seen:
            seen.add(a)
            (b,s),(c,t)=adj[a]
            if b==v and k:
                b,s=c,t
            p[k%2]^=s
            k+=1
            v,a=a,b
        assert a==x
        if k%2:odd+=1
        else:sig.append(p)
    if odd:return 'odd%d'%odd
    # if total arc labels of a component ≠0, contradiction as pair of PM can change label alone if given label makes this odd
    R={0}
    for p in sig:R={s^t for s in R for t in p}
    if 0 in R:return 'yes'
    return 'bad' + str(sorted(R))

if __name__=="__main__":
    for d in (1,2,3):
        print('d',d,Counter(pred(4,A) for A in arrangements(d)),flush=True)
        if d==2:
            S=[A for A in arrangements(d) if pred(4,A)!='yes']
            print(Counter(tuple(pred(n,A) for n in [4,6,8])for A in S))
            print(S[:5])
