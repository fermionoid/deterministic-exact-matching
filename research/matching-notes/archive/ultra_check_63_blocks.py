"""All labelled six-vertex matching-covered connected simple graphs except the bipartite ones.
Check the combinatorial part of the threshold argument for all closed P,N and all PMs.
"""
from itertools import combinations
from collections import Counter
from functools import lru_cache

def submasks(mask):
    s=mask
    while True:
        yield s
        if not s:break
        s=(s-1)&mask
def bits(mask):
    while mask:
        i=mask&-mask
        yield i
        mask^=i

def audit(n=6):
    V=(1<<n)-1
    edges=[(1<<i)|(1<<j) for i,j in combinations(range(n),2)]
    @lru_cache(None)
    def pm(S):
        if S==0:return (0,)
        a=S&-S
        return tuple((1<<i)|tail for i,e in enumerate(edges)
                     if e&a and e&S==e for tail in pm(S^e))
    PM=pm(V)
    all_graphs={0}
    for m in PM:all_graphs|={G|m for G in all_graphs}
    tuples={m:tuple(edges[b.bit_length()-1] for b in bits(m)) for m in PM}
    cut={S:sum(1<<i for i,e in enumerate(edges) if (e&S).bit_count()==1) for S in range(1<<n)}
    inside={S:sum(1<<i for i,e in enumerate(edges) if (e&S)==e) for S in range(1<<n)}
    count=Counter()
    split_example=None
    for G in sorted(all_graphs):
        if any(not G&cut[S] for S in range(1,V)):continue
        if any(G&cut[S]==G for S in range(1,V)):continue
        count['graphs']+=1
        family=[m for m in PM if m&G==m]
        # All factor-critical nonsingleton odd sets, independently by PM enumeration.
        flowers=[F for F in range(1,V) if F.bit_count() in (3,5) and
                 all(any(m&G==m for m in pm(F^i)) for i in bits(F))]
        for N in range(V+1):
            if inside[N]&G:continue
            nei=0
            for b in bits(cut[N]&G):nei|=edges[b.bit_length()-1]&~N
            for W in submasks(V&~(N|nei)):
                P=W|nei;S=P|N
                if not S:continue
                E=P.bit_count()-N.bit_count()
                assert E>0
                count['closed']+=1
                for F in flowers:
                    if F&S:
                        assert (P&F).bit_count()>(N&F).bit_count()
                        count['flower']+=1
                U=cut[S]|inside[P]
                for m in family:
                    q=m&U
                    assert (q&cut[S]).bit_count()+2*(q&inside[P]).bit_count()==E
                    # Every other PM extending the fixed edges has the same set of selected edges.
                    assert all((a&q)!=q or (a&U)==q for a in family)
                    count['split']+=1
                # Dropping the factor-critical qualification may fail.
                if split_example is None and N:
                    for F in range(1,V):
                        if F.bit_count()==3 and (F&N) and (F&P).bit_count()==(F&N).bit_count():
                            split_example=(G,P,N,F)
                            break
    print('six vertices',dict(count),'first unprepared failure',split_example)
if __name__=='__main__':audit()

