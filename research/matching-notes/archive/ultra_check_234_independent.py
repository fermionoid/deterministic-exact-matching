"""Independent physical check of pole_failure.md. Python 3, no project imports."""
from array import array
from collections import Counter
from itertools import combinations
from json import loads
from math import prod
from pathlib import Path

data=loads(Path(__file__).with_name("pole_moments.json").read_text())
groups=[]
for item,h,count in [("pairs",2,16),("quads",4,248)]:
    assert len(data[item])==count
    for g in data[item]:
        assert len(g)==h and all(type(x) is int and x>0 and x%2==0 for x in g)
        groups.extend([tuple(g),tuple(-x for x in g[::-1])])
groups.sort()
P=[x for g in groups for x in g]
assert P==sorted(P) and min(y-x for x,y in zip(P,P[1:]))==30
L=P[-1]
assert P[0]==-L and L==1119994
shift=L+23
n=2*shift+2
assert n==2240036
mate=array('i',[-1])*n
def chord(i,j):
    assert 0<=i<n and 0<=j<n and abs(j-i)>1 and mate[i]==mate[j]==-1
    mate[i]=j
    mate[j]=i
    return min(i,j)

chord(0,n-1)
owner={}
expected=set()
for index,g in enumerate(groups):
    x=[v+shift for v in g]
    edges=[(x[0],x[1]),(x[-2]+1,x[-1]+1)]
    if len(g)==4:
        edges.extend([(x[0]+1,x[2]),(x[1]+1,x[3])])
    a=tuple(sorted(chord(i,j) for i,j in edges))
    for c in a:owner[c]=index
    expected.add(a)
assert len(owner)==2048
# Fill maximal free runs detected from the array itself.
lengths=[]
v=0
while v<n:
    if mate[v]>=0:
        v+=1
        continue
    lo=v
    while v<n and mate[v]<0:v+=1
    assert (v-lo)%2==0 and v-lo>=22
    lengths.append((v-lo)//2)
    chord(lo+1,v-2)
    for k in range(lo,v-2,2):
        chord(k,k+3)
assert len(lengths)==2049 and sum(lengths)+len(owner)+1==n//2
print("positions, chords, shift, gap count, range of half-lengths",n,n//2,shift,len(lengths),min(lengths),max(lengths))

# Complete sweep. At a closing point, later starts still open are precisely crossings.
live=set()
crossings=Counter()
deg=Counter()
adj=set()
cuts={}
peak=0
for v,w in enumerate(mate):
    assert mate[w]==v and abs(v-w)>1
    if v<w:
        live.add(v)
    else:
        live.remove(w)
        for a in live:
            if a<=w:continue
            assert w!=0 and owner.get(w)==owner.get(a)
            if w in owner:
                crossings["group"]+=1
                deg[w]+=1
                deg[a]+=1
                adj.add((w,a))
            else:
                crossings["filler"]+=1
    if v in owner or (v>w and w in owner):
        cuts[v]=tuple(sorted(live))
    peak=max(peak,len(live))
assert not live
for h in expected:
    assert all((a,b) in adj for a,b in zip(h,h[1:]))
    assert sum(deg[c] for c in h)==2*(len(h)-1)
print("all crossings, max active",crossings,peak)

# Start each simple alternating cycle on its smallest blue edge, from left to right.
# The other direction is thereby excluded. No assumption about the separators.
found={}
def extend(start,path,exit_point,roads):
    for x in (exit_point-1,exit_point+1):
        if x<0 or x>=n:continue
        if x==start:
            key=tuple(sorted(path))
            assert key not in found
            found[key]=tuple(sorted(roads+[min(exit_point,x)]))
        elif len(path)<4:
            y=mate[x]
            a=min(x,y)
            if a>start and a not in path:
                extend(start,path+[a],y,roads+[min(exit_point,x)])
for i,j in enumerate(mate):
    if i<j:extend(i,[i],j,[])
assert set(found)==expected
print("cycles by half length",Counter(map(len,found)))
pairs=[k for k in found if len(k)==2]
changes=[(k,found[k]) for k in found if len(k)==4]
for a,b in combinations(pairs,2):
    assert not set(a).intersection(b)
    changes.append((tuple(sorted(a+b)),tuple(sorted(found[a]+found[b]))))
assert len(changes)==len(set(changes))==992

# Test road legality, coverage, and sign relative to the all-blue PM
solutions=[]
for blue,red in changes:
    assert sorted([p for j in red for p in (j,j+1)])==sorted([p for a in blue for p in (a,mate[a])])
    assert sorted(cuts[j] for j in red)==[(0,c) for c in blue]
    assert all(j%2==1 for j in red)
    lost=sum(deg[a] for a in blue)-sum((a,b) in adj for a,b in combinations(blue,2))
    solutions.append(((-1)**lost,blue))
print("all solutions by relative sign",Counter(s for s,k in solutions))

# Unshifted quartic coefficients by elementary symmetric functions.
# Independently evaluate the shifted bivariate expression at a full 5 x 5 grid.
for end in (0,1):
    def key(a):
        return mate[a] if end else a
    table={1:[0]*5,-1:[0]*5}
    for s,blue in solutions:
        roots=[key(a)-shift for a in blue]
        for q in range(5):
            table[s][q]+=sum(prod(-x for x in sub) for sub in combinations(roots,q))
    assert table[1]==table[-1]
    print("endpoint",end,"quartic descending",table[1])
    for z in range(-7,-2):
        for u in range(5):
            val=sum(s*prod(u*(z-key(a))-1 for a in blue) for s,blue in solutions)
            assert val==0
print("checked both 5 x 5 integer grids")

