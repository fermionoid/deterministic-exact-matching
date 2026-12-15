"""Verify both counterexamples by direct placement of the four physical chords."""
from itertools import product
from collections import Counter
from ultra_check_178_probe import tally, completions

def verify(case):
    C=[(0,3,1),(1,5,case),(2,6,1-case),(4,7,0)]
    assert completions(3,C,2) and completions(3,C[3:],2)
    R=[(a,t) for a in range(1,6) for t in range(5)]+[(0,4),(6,0),(7,2)]
    W=[(a,t) for a in range(7) for t in range(4)]
    def images(i,j,c):
        return [(a,b) for a,b in product(R,W)
                if {a[0],b[0]}=={i,j} and a[1]==b[1]+c]
    P=[(i,i+1,1-i%2) for i in range(6)]
    adj={v:[] for v in R}
    for e in P:
        for v,w in images(*e):adj[v].append(w)
    allplacements=[images(*e) for e in C]
    print('case',case,'choices',list(map(len,allplacements)))
    stat=Counter()
    for pose in product(*allplacements):
        M=dict(pose)
        # Original chords cover different vertices so all placements are disjoint.
        assert len(M)==len(set(M.values()))==4
        free=set(W)-set(M.values())
        while free:
            cand=[(v,[w for w in adj[v] if w in free]) for v in R if v not in M]
            v,opts=min(cand,key=lambda x:len(x[1]))
            if not opts:break
            if len(opts)>1:
                rev=[(w,[u for u,o in cand if w in o]) for w in free]
                w,rows=min(rev,key=lambda x:len(x[1]))
                if not rows:break
                assert len(rows)==1
                v=rows[0]
            else:
                w=opts[0]
            M[v]=w
            free.remove(w)
        if free:
            stat[0]+=1
            continue
        perm=[W.index(M[v]) for v in R]
        inv=sum(a>b for j,b in enumerate(perm) for a in perm[:j])
        nminus=sum(v[0]>w[0] for v,w in M.items())
        sign=(-1)**(inv+nminus)
        used=Counter(tuple(sorted((v[0],w[0]))) for v,w in M.items())
        assert all(used[i,i+1]==4 for i in range(6))
        print('pose',pose,'inversions',inv,'negative',nminus,'sign',sign)
        stat[sign]+=1
    print(stat)
    expected=(2,0) if case==0 else (0,0)
    assert (stat[1]+stat[-1],stat[1]-stat[-1])==tally(3,tuple(C),2)==expected
if __name__=='__main__':
    for case in (0,1):verify(case)


def bipartite():
    for S,expected in [
        (((0,3,1),(2,5,0),(4,9,0),(1,6,1),(8,11,1),(7,10,0)),(6,0)),
        (((0,3,1),(2,7,1),(4,9,0),(6,11,0),(1,8,1),(5,10,0)),(0,0))
    ]:
        assert sorted(x for u,v,c in S for x in (u,v))==list(range(12))
        assert all(v-u in [3,5,7,9] for u,v,c in S)
        assert completions(5,S,3)
        lower=[]
        for bits in range((1<<len(S))-1):
            Q=tuple(e for i,e in enumerate(S) if bits>>i&1)
            if completions(5,Q,3):lower.append((Q,tally(5,Q,3)))
        assert lower
        actual=tally(5,S,3)
        assert actual==expected
        print('bipartite',S,actual,'smaller supports',lower)
if __name__=='__main__':
    bipartite()
