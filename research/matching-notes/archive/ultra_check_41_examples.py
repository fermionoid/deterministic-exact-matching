"""Independent edge-ID verification for the two manuscripts, standard library only."""
from itertools import combinations
from collections import Counter

def matchings(n, edges):
    inc = [[] for _ in range(n)]
    for j,(x,y) in enumerate(edges):
        inc[x].append((j,y))
        inc[y].append((j,x))
    def rec(S):
        if not S:
            yield ()
            return
        x=min(S)
        for j,y in inc[x]:
            if y in S:
                for other in rec(S-{x,y}):
                    yield tuple(sorted((j,)+other))
    return sorted(rec(set(range(n))))

def valid(E,S,U):
    return Counter(v for j in S for v in E[j])==Counter(U)

def intersections(arcs):
    return [(a,b) for a,b in combinations(arcs,2)
            if sum(min(arcs[a])<x<max(arcs[a]) for x in arcs[b])==1]

def check_example():
    E=[(i,(i+1)%8) for i in range(8)]+[(8,9),(0,4),(2,6),(1,8),(5,8),(3,9),(7,9),(1,7)]
    O={8,9}
    F={8}
    arcs={'h':(0,4),'g':(2,6),'e':(1,7),'f':(3,5)}
    A={'h':(8,9),'g':(8,10),'e':(11,14),'f':(12,13)}
    B=dict(arcs,e=(1,3),f=(5,7))
    A2=dict(A,e=(11,13),f=(12,14))
    for T,R in [(arcs,A),(B,A2)]:
        assert sorted(v for pair in T.values() for v in pair)==list(range(8))
        assert all(valid(E,R[z],O|set(T[z])) for z in R)
    assert intersections(arcs)==[('h','g'),('h','e'),('h','f')]
    assert intersections(B)==[('h','g'),('g','e'),('g','f')]
    print('trees',intersections(arcs),intersections(B))
    assert Counter(sum(A.values(),()))==Counter(sum(A2.values(),()))
    for m in [15,16]:
        G=E[:m]
        allpm=matchings(10,G)
        cuts=[sum((x in S)!=(y in S) for x,y in G)
              for size in [3,5] for S in combinations(range(10),size)]
        print('m',m,'odd cut min',min(cuts),'matchings',allpm)
        assert min(cuts)==5 and len(allpm)==(6 if m==15 else 8)
        if m==15:
            assert Counter(sum(allpm,()))==Counter({i:2 for i in range(m)})
        base=set((0,2,4,6,8))
        for scenario,weights,tags,mod,expected in [
            ('unit', [0]*9+[1]*6+[3], {9,12,14,15},2,(6,1,None if m==15 else 7)),
            ('binary', [0]*9+[1,1,0,0,0,0,1], {9,12,14,15},2,(2,1,None if m==15 else 3)),
            ('red mod 2',[int(i in {8,9,12,13,15}) for i in range(16)],
             {8,9,12,13,15},2,(1,1,None if m==15 else 3)),
            ('red mod 3',[int(i in {8,9,11,14,15}) for i in range(16)],
             {8,9,11,14,15},3,(1,1,2 if m==15 else 1))]:
            def cost(X): return sum(weights[i] for i in X)
            def tag(X): return sum(i in tags for i in X)
            real=[(cost(S)-cost(base),(tag(S)-tag(base))%mod) for S in allpm]
            w=sum(cost(M)-cost(F) for M in A.values())
            p=sum(tag(M)-tag(F) for M in A.values())%mod
            g=min((c for c,t in real if t),default=None)
            print(scenario,'w,p,g',w,p,g,'real',sorted(real))
            assert min(c for c,t in real)==0 and (w,p,g)==expected
            if scenario in ['unit','binary','red mod 2'] and m==16:
                assert [S for S,(_,t) in zip(allpm,real) if t]==[(9,10,12,13,15)]
                assert cost(A['e'])-cost(F)<weights[15] and (tag(A['e'])-tag(F)-tag([15]))%mod==0
            if scenario in ['unit','binary']:
                assert sum(c==0 for c,t in real)==2

def check_double():
    rows=[[3,4,None,1,2,None],[5,3,0,4,5,2,0,1]]
    ends=[[] for _ in range(6)]
    D=[]
    start=0
    for row in rows:
        for i,x in enumerate(row):
            D.append((start+i,start+(i+1)%len(row)))
            if x is not None: ends[x].append(start+i)
        start+=len(row)
    M=matchings(14,list(map(tuple,ends))+D)
    proj=Counter(tuple(i for i in S if i<6) for S in M)
    print('double cone',proj)
    assert proj==Counter({():4,(0,1,2):1,(0,3,4):1,(1,3,5):1,(2,4,5):1})
    cols=[set(x) for x in proj if x]
    assert {frozenset(j for j,C in enumerate(cols) if i in C) for i in range(6)}==set(map(frozenset,combinations(range(4),2)))

if __name__=='__main__':
    check_example()
    check_double()
