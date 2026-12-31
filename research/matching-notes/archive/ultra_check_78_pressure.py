"""Run exact graph comparisons, including deliberately weakened variants."""
from ultra_check_78_reduction import *
from sys import setrecursionlimit
from gc import collect
setrecursionlimit(10000)

def compare():
    hist=Counter()
    fid=0
    def do(n,edges,tree,reverse=False,seed=None):
        nonlocal fid
        fid+=1
        A,F,U,D,deg=validate(n,edges,fid if seed is None else seed,tree,reverse)
        hist['tests']+=1
        hist['bipartite' if D is not None else 'non-bipartite']+=1
        hist['cubic' if tree else 'raw']+=1
        if len(A.edges)!=U.bit_count():hist['pruned']+=1
        hist['max order']=max(hist['max order'],A.n)
        hist['max depth cubic' if tree else 'max depth raw']=max(hist['max depth cubic' if tree else 'max depth raw'],D or 0)
        hist['max degree cubic' if tree else 'max degree raw']=max(hist['max degree cubic' if tree else 'max degree raw'],deg)
        collect()
        return A,F,U,D,deg
    # Every simple four-vertex instance with a PM, <=4 edges, <=2 red.
    for m in range(2,5):
        for S in combinations(combinations(range(4),2),m):
            for col in product(range(2),repeat=m):
                if sum(col)>2:continue
                G=[(*uv,r) for uv,r in zip(S,col)]
                if not direct(4,G):continue
                hist['simple inputs']+=1
                do(4,G,True)
                if col[0]==0:
                    do(4,G,False)
                if colors(4,G) is None and 1 in col:
                    do(4,G,True,True)
    # Parallel edges carry separate identities. Also test a nonbipartite case with d=3.
    for m in range(1,4):
        for colorset in product(range(2),repeat=m):
            do(2,[(0,1,z) for z in colorset],True)
    do(4,[(0,1,1),(0,2,1),(1,2,0),(2,3,1)],True)
    do(4,[(0,1,1),(0,2,1),(1,3,1),(2,3,1)],True)
    for tree in (True,False):
        A,F,U,D,deg=do(2,[(0,1,0)]*3,tree,False,3)
        assert D==(5 if tree else 2) and deg==(3 if tree else 5)
        assert F[A.C]==3
        print('tight',tree,'order',A.n,'depth',D,'degree',deg,'depth after pruning',depth(A,U))
    print('comparison',dict(hist))

def small_cases():
    # General perfect-matching enumerator, only terminal positions are externally deleted.
    for sig in product((0,1),repeat=2):
        A=Out()
        l,r=A.unit()
        # Simulate external use through forced new leaves.
        for x,flag in zip((l,r),sig):
            if flag:A.edge(x,A.vertices(1)[0])
        got,used=enumerate_pm(A)
        print('unit',sig,dict(got))
        assert got==({(0,0):1,(1,0):2} if sig==(0,0) else {(2,0):1} if sig==(1,1) else {})
    for size in (2,3):
        for occupied in product((0,1),repeat=size+1):
            # Externally used matching vertices are adjacent to a leaf.
            A=Out()
            v=A.vertices(2*(size-1))
            for i in range(len(v)-1):
                A.edge(v[i],v[i+1])
            slots=(v[0],v[1],v[-1]) if size==2 else (v[0],v[1],v[3],v[3])
            for point,flag in zip(slots,occupied):
                if flag:A.edge(point,A.vertices(1)[0])
            pm,_=enumerate_pm(A)
            assert sum(pm.values())==(sum(occupied[1:])==occupied[0])
    print('branch boundary patterns',8+16)
    for h in (1,2):
        A=construct(2,[(0,1,1,1)],Random(23),height=h)
        vals,_=enumerate_pm(A)
        e,L,R,f,g=A.extra[0]
        m,_=enumerate_pm(A,forced=e|R|g)
        print('one red, h',h,'C',A.C,'at C',sum(n for (k,_),n in vals.items() if k==A.C),
              'mix maximum',max(k for k,_ in m))
        assert max(k for k,_ in m)==A.C-h+1
        assert vals[A.C,1]==(2 if h==1 else 0)
    A=construct(2,[(0,1,1,1)],Random(23),reverse=True)
    assert colors(A.n,A.edges) is None
    print('opposite non-adapted port assignment creates an odd cycle')
    for red in (0,1):
        src=[(0,1,0),(1,2,red),(2,3,0)]
        A,F,U,D,deg=validate(4,src,7,True)
        assert F[A.C]==1 and F[A.C+1]==0
        print('P4 middle color',red,'unused edges',len(A.edges)-U.bit_count(),'d',A.d)
    # A possible fixed all-NO extension for early rejection, including d=0.
    for r in range(3):
        n=2*r+2
        A=construct(n,[(i,r+1+i,1,1<<i) for i in range(r)],Random(4),
                    forcedF=list(zip(range(r+1),range(r+1,2*r+2))))
        hist,_=enumerate_pm(A)
        assert max(z for z,m in hist)<A.C
    print('early NO extension tested d=0,1,2')

if __name__=='__main__':
    small_cases()
    compare()
