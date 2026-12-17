"""Independent vertex-cut, bags, item-tree, and formal-hole oracles."""
from itertools import combinations, product
from collections import Counter
import random
import blue_tree as T
from blue_regions import Regions


def subsets(items):
    v=tuple(items)
    for i in range(len(v)+1):
        yield from combinations(v,i)


def adj(n,edges):
    G=[set() for _ in range(n)]
    for i,j in edges:
        G[i].add(j)
        G[j].add(i)
    return G


def cut_tests():
    H=set(range(4))
    def blocked(X):
        reach=set(R)
        for _ in H: reach |= set().union(*(G[v] for v in reach))-X
        return not (reach&S)
    count=0
    for E in subsets(combinations(range(4),2)):
        G=adj(4,E)
        for code in product(range(3),repeat=4):
            R,S=({i for i,w in enumerate(code) if w==v} for v in (1,2))
            opt=next((len(Z) for Z in subsets(H-R-S) if blocked(set(Z))),99)
            for lim in range(3):
                X=T.cut(H,G,R,S,lim)
                assert (X is None)==(opt>lim)
                if X is not None:
                    assert len(X)==opt and not X&(R|S) and X<=H and blocked(X)
                count+=1
    print("cut",count)


def bags(n,E,maxb):
    G=adj(n,E)
    for b in range(1,maxb+1):
        B=T.decompose(G,b)
        if B is not None: break
    assert B is not None and 0<len(B)<=n
    seen=set()
    for i,(X,p) in enumerate(B):
        assert (p==-1 if i==0 else 0<=p<i)
        assert len(X)<=4*b+1 and X-seen
        assert X&seen<=(B[p][0] if p>=0 else set())
        seen.update(X)
    assert seen==set(range(n))
    assert all(any(i in X and j in X for X,_ in B) for i,j in E)
    tree=T.leaf_tree(n,E)
    items=[set(e) for e in E]+[{i} for i in range(n)]
    N=len(items)
    incidence=[{i for i,X in enumerate(items) if v in X} for v in range(n)]
    w=0
    def visit(tree):
        nonlocal w
        if type(tree)==int:
            L,h={tree},0
        else:
            A,l=visit(tree[0])
            C,r=visit(tree[1])
            assert A.isdisjoint(C)
            L,h=A|C,max(l,r)+1
        w=max(w,sum(bool(I&L and I-L) for I in incidence))
        return L,h
    L,h=visit(tree)
    assert L==set(range(N)) and h<=((N-1).bit_length()+1)**2
    assert w<=2*(4*b+1)
    return (b,len(B),w,h)


def tree_tests():
    rng=random.Random(8102)
    stats=[]
    for n in range(1,6):
        for E in subsets(combinations(range(n),2)):
            stats.append(bags(n,E,n))
    for width in (0,1,2,3):
        for n in (14,25,60):
            for _ in range(4):
                # Partial path of cliques with random labelling
                perm=rng.sample(range(n),n)
                E=[(perm[i],perm[j]) for i in range(n) for j in range(i+1,min(n,i+1+width))
                   if rng.random()<.92]
                stats.append(bags(n,E,width+1))
    for n in (45,201):
        stats.append(bags(n,[(i,n-1) for i in range(n-1)],2))
        stats.append(bags(n,[(i,i+1) for i in range(n-1)],2))
    print("bags/leaf trees",len(stats),"max b, bags, w, h",list(map(max,zip(*stats))))


def oracle(n,E,tree,stats):
    """A different expansion: list actual selected blue subsets, not child
    table transitions. A hole supplies ONE sorted, possibly fictitious word."""
    R=Regions(n,E,tree)
    m=len(E)
    N=n+m
    vertices=[set(e) for e in E]+[{i} for i in range(n)]
    below=[]
    words=[]
    D=[]
    I=[]
    inc=[{e for e,X in enumerate(vertices) if v in X} for v in range(n)]
    for i,node in enumerate(R.child):
        if node is None:
            below.append({i})
            words.append([i])
        else:
            a,b=node
            below.append(below[a]|below[b]|{i})
            words.append(words[a]+words[b])
        L=set(words[i])
        D.append([v for v in range(n) if inc[v]&L and inc[v]-L])
        I.append({v for v in range(n) if inc[v]<=L})
        assert D[i]==R.boundary[i]
        assert len(R.cover[i])==1<<len(D[i])
        for s,mask in enumerate(R.cover[i]):
            X=I[i]|{v for j,v in enumerate(D[i]) if s>>j&1}
            assert mask==sum(1<<v for v in X)
    def state(i,X):
        return sum(1<<j for j,v in enumerate(D[i]) if v in X)
    for e in range(N):
        want=0
        for u in range(N,len(below)):
            a,b=R.child[u]
            if e in below[a]: want+=R.q[u]*state(a,vertices[e])
            if e in below[b]: want+=R.q[u]*state(b,vertices[e])*(1<<len(D[a]))
        assert R.scores[e]==want
    for i in range(len(below)):
        expected={}
        for z in [None]+sorted(below[i]):
            removed=below[z] if z is not None else set()
            free=below[i]-removed
            choices=[e for e in free if e<m]
            for v in range(1<<len(D[z]) if z is not None else 1):
                Z=set() if z is None else I[z]|{u for j,u in enumerate(D[z]) if v>>j&1}
                for blue in subsets(choices):
                    stats["subsets"]+=1
                    X=Z.union(*(vertices[e] for e in blue))
                    if len(X)!=len(Z)+2*len(blue) or not I[i]<=X: continue
                    # Every mandatory interior vertex below i is incident only
                    # within its own subtree so is already covered there.
                    def vals(a):
                        V=Z.copy() if z in below[a] else set()
                        for e in blue:
                            if e in below[a]: V.update(vertices[e])
                        assert I[a]<=V
                        return state(a,V)
                    score=0
                    for u in free:
                        if u>=N:
                            a,b=R.child[u]
                            score+=R.q[u]*(vals(a)+vals(b)*(1<<len(D[a])))
                    code=sum(1<<e for e in blue)
                    seq=[]
                    for e in words[i]:
                        if z is not None and e==words[z][0]: seq.extend(sorted(Z))
                        if e in blue: seq.extend(sorted(vertices[e]))
                    sig=(-1)**sum(a>b for j,a in enumerate(seq) for b in seq[j+1:])
                    key=(z,v,state(i,X))
                    expected.setdefault(key,[]).append((score,code,sig))
        actual={(z,v,s):val for (z,v),group in R.table[i].items() for s,val in group.items()}
        assert actual.keys()==expected.keys()
        for key,options in expected.items():
            stats["cells"]+=1
            stats["competing"]+=len(options)>1
            opt=max(options)
            assert sum(val[0]==opt[0] for val in options)==1
            assert actual[key]==opt,(n,E,tree,i,key,opt,actual[key])
    stats["trees"]+=1
    stats["nonzero q"]+=sum(bool(q) for q in R.q)


def region_tests():
    rng=random.Random(8103)
    stats=Counter()
    for n in (2,3,4,5,6):
        Es=list(combinations(range(n),2))
        if n<=4:
            graphs=subsets(Es)
        else:
            graphs=[rng.sample(Es,rng.randint(3,8)) for _ in range(20)]
        for E in graphs:
            tree=T.leaf_tree(n,E)
            oracle(n,E,tree,stats)
            leaves=list(range(n+len(E)))
            rng.shuffle(leaves)
            while len(leaves)>1:
                a=leaves.pop(rng.randrange(len(leaves)))
                b=leaves.pop(rng.randrange(len(leaves)))
                leaves.append((a,b))
            oracle(n,E,leaves.pop(),stats)
    print("regions",dict(stats))


if __name__=="__main__":
    cut_tests()
    tree_tests()
    region_tests()

