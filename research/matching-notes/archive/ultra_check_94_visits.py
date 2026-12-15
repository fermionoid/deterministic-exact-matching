"""Check the sign word directly from the vertex sequence of a simple alternating path."""
from random import Random
from itertools import combinations
from collections import Counter
rng=Random(941108)
stats=Counter()


def sample(special):
    # Allocate disjoint paired vertices. The component map omits the barrier B.
    nxt=0
    comp={}
    gates={}
    marked=set()
    def pair(left,right):
        nonlocal nxt
        t=nxt
        nxt+=2
        if left>=0: comp[t]=left
        if right>=0: comp[t+1]=right
        return t
    if special:
        ports=[pair(-1,0) for _ in range(3)]
        marked.update(ports)
        if rng.randrange(3)==0:
            pair(0,0)
    else:
        marked.add(pair(-1,-1))
    for label in range(1,1+rng.randrange(3,6)):
        gates[label]=pair(-1,label)
        if rng.randrange(4)==0:
            pair(label,label)
    A=[set() for _ in range(nxt)]
    for v,w in combinations(range(nxt),2):
        if v^1==w:
            continue
        if v in comp and w in comp and comp[v]!=comp[w]:
            continue
        if rng.random() < (.45 if v in comp and w in comp else .13):
            A[v].add(w)
            A[w].add(v)
    for c in set(comp.values()):
        block=[v for v in comp if comp[v]==c]
        for t,u in zip(block,block[1:]):
            if t^1!=u:
                A[t].add(u)
                A[u].add(t)
    return A,comp,gates,marked


def run(A,comp,gates,marked):
    def extend(row,vertices):
        yield vertices
        for v in A[vertices[-1]]:
            if v not in vertices:
                yield from extend(row+1,vertices+[v,v^1])
    def project(p):
        sig=[]
        visits=[]
        i=0
        while i<len(p):
            v=p[i]
            if v not in comp:
                i+=1
                continue
            start=i
            block=comp[v]
            while i<len(p) and p[i] in comp:
                assert comp[p[i]]==block
                i+=1
            # M exactly on (0,1),(2,3),... along the expanded vertex sequence.
            enter="M" if start%2 else "N"
            leave="M" if i%2 else "N"
            typ=enter+leave
            visits.append((block,typ))
            assert block==0 or typ!="MM"
            word=0 if block==0 or typ=="NN" else (1 if typ=="MN" else -1)
            for j in range(start//2,(i-1)//2+1):
                u=p[2*j]
                if (u&~1) not in marked:
                    sig.append((j,word,block))
            if block and word:
                t=start//2 if word==1 else (i-1)//2
                u=p[2*t]
                assert (u&~1)==gates[block]
                assert (u not in comp)==(word==1)
        return visits,sig
    for start in range(len(A)):
        for p in extend(0,[start,start^1]):
            cross=[t for t,v in enumerate(p[::2]) if (v&~1) in marked]
            if p[0] not in comp and p[-1] not in comp:
                visits,sig=project(p)
                assert not any(t=="NN" for b,t in visits)
                ordinary=[c for c,t in visits if c]
                assert len(set(ordinary))==len(ordinary)
                spec=[t for c,t in visits if c==0]
                if len(marked)==1:
                    assert len(cross)==1 and not spec
                    lo=hi=cross[0]
                    stats["internal"]+=1
                else:
                    assert spec in (["MM"],["MN","MM"],["MM","NM"])
                    assert len(cross)==len(spec)+1
                    lo,hi=(cross[-2:] if spec[0]=="MN" else cross[:2])
                    stats["+".join(spec)]+=1
                assert all(not c or (i<lo and sign==1) or (i>hi and sign==-1)
                           for i,sign,c in sig)
            elif not cross:
                visits,sig=project(p)
                assert len(sig)*2==len(p)
                signs=[s for j,s,c in sig]
                assert signs==sorted(signs)
                neutral={c for j,s,c in sig if s==0}
                assert len(neutral)<=1
                ordinary=[c for c,t in visits if c and t!="NN"]
                assert len(ordinary)==len(set(ordinary))
                if neutral.intersection(ordinary):
                    stats["neutral repeat"]+=1
                if 1 in signs and -1 in signs and not neutral:
                    stats["strict jump"]+=1
                stats["outer"]+=1
            else:
                stats["other"]+=1


if __name__=="__main__":
    for j in range(600):
        run(*sample(j%2))
    print(dict(stats))

