"""Check seams and repeated walks by two-state reachability, no simple-path restriction."""
from itertools import combinations, product
from random import Random
import third_turn as tt

def edge(a,b):return (a,b) if a<b else (b,a)

def run(h,U,V,t):
    O=tt.wire(h,U,V,t)
    p=tt.shift(O)
    n=len(O)
    L=16*(t+2); b=3*h-len(U)-len(V);H=b*L
    assert n==3*h+6*H and n%2 and len(set(O))==n
    assert all(i!=j and p[p[j]]==i for i,j in enumerate(p))
    assert all(O[j]==((O[i][0]+1)%3,O[i][1]) for i,j in enumerate(p))
    colors=[list(range(n)),list(p),[p[i] for i in p]]
    E=[{edge(z[i-1],z[i]) for i in range(n)} for z in colors]
    common=set(U)&set(V)
    assert len(E[0]&E[1])==len(E[1]&E[2])==len(E[2]&E[0])==len(common)
    # Directly reconstruct the edge types in each sheet.
    old=[[set() for _ in range(3)] for _ in range(3)]
    for c in range(3):
        cross=[]; deleted={}; rest=set()
        for u,v in E[c]:
            a,i=O[u];z,j=O[v]
            if i<h and j<h:
                assert a==z
                old[c][a].add(edge(i,j))
            elif i>=h and j>=h:
                assert a==z
                if (i-h)%2:i,j=j,i
                assert (i-h)%2==0 and (j-h)%2==1
                e=(i-h)//2;o=(j-h)//2
                assert (o-e)%H in [3*((a-c)%3),3*((a-c)%3)+1]
                rest.add((a,e,o))
            else:
                if i>=h:a,z,i,j=z,a,j,i
                odd=(j-h)%2
                pos=((j-h)//2-odd*3*((z-c)%3))%H
                assert pos%L==0
                deleted.setdefault((z,pos),[]).append(odd)
                if a!=z:
                    assert z==(a+1)%3 and not odd
                    cross.append((a,z))
        assert len(cross)==3 and len(set(cross))==3
        assert len(deleted)==b and all(sorted(v)==[0,1] for v in deleted.values())
        assert len({pos for z,pos in deleted})==b
        assert all((a,i,(i+3*((a-c)%3))%H) not in rest for a,i in deleted)
        assert all(old[c][a]==[set(U),set(),set(V)][(a-c)%3] for a in range(3))
    g=[[[] for _ in range(n)] for _ in range(2)]
    for c in (0,1):
        for u,v in E[c]:g[c][u].append(v);g[c][v].append(u)
    # State = (physical vertex, next color).  Use both possible starts.
    # A rotation of any offending alternating closed walk starts at a new vertex.
    for i,(_,u) in enumerate(O):
        if u<h:continue
        assert sum(O[j][1]<h for c in (0,1) for j in g[c][i])<=1
        for c in (0,1):
            front={i}
            for step in range(1,t+1):
                adj=g[c^((step-1)%2)]
                front={v for w in front for v in adj[w]}
                if step%2==0:
                    assert i not in front,(h,U,V,t,i,c,step)

def main():
    rng=Random(210)
    tests=0
    for t in (0,1,2,3,4,6,7,10,16,25):
        run(1,(),(),t);tests+=1
    F=[tuple(combinations(range(3),2))]
    paths=[C for j in range(3) for C in combinations(F[0],j)]
    for U,V in product(paths,repeat=2):
        run(3,U,V,6);tests+=1
    for h in (5,7):
        def path():
            a=list(range(h));rng.shuffle(a)
            return [edge(x,y) for x,y in zip(a,a[1:]) if rng.randrange(4)]
        for t in (5,8,11,16):
            run(h,path(),path(),t);tests+=1
    print('walk/structure checks',tests)
if __name__=='__main__':main()
