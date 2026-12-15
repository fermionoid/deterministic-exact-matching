"""Integer audit of full-support faces, arbitrary maximal laminar choices,
projections, path supports, and unit-ray reduction. No external packages."""
from collections import Counter
from itertools import combinations
from random import Random
from functools import lru_cache
from ultra_check_43_cert import EIGHT,EXP,PET,bits,ids,matchings,union,cut,irank,shores,cross

stats=Counter()
def sub(x,y):return x&y==x
def lam(a,b):return not a&b or sub(a,b) or sub(b,a)

def maximal(T):
    adjacency={s:{t for t in T if s!=t and lam(s,t)} for s in T}
    def bron(C,L,R):
        if not L and not R:
            yield tuple(sorted(C))
            return
        u=max(L|R,key=lambda s:len(L&adjacency[s]))
        for v in sorted(L-adjacency[u]):
            yield from bron(C+[v],L&adjacency[v],R&adjacency[v])
            L.remove(v)
            R.add(v)
    yield from bron([],set(T),set())

def edges_of_tree(U,L):
    return {s:min([t for t in (*L,U) if s!=t and sub(s,t)],key=int.bit_count) for s in L}

def groups_of_vertices(U,L):
    par=edges_of_tree(U,L)
    for s in (*L,U):
        kids=[t for t in L if par[t]==s]
        parts=kids+[1<<v for v in ids(s^union(kids))]
        if s!=U:parts.append(U^s)
        assert all(t.bit_count()%2 for t in parts)
        yield parts

def block(parts,E):
    which={v:j for j,t in enumerate(parts) for v in ids(t)}
    local=[(which[x],which[y]) for x,y in E]
    visible=bits(j for j,(x,y) in enumerate(local) if x!=y)
    return local,visible

def pathcheck(U,L,changed):
    par=edges_of_tree(U,L)
    deg=Counter(v for s in changed for v in (s,par[s]))
    return bool(changed) and len(deg)==len(changed)+1 and max(deg.values())<=2

def connected(n,E):
    S=1
    for _ in range(n):
        S|=union((1<<x)|(1<<y) for x,y in E if S&((1<<x)|(1<<y)))
    return S==(1<<n)-1

def audit(n,E):
    m=len(E)
    if not connected(n,E):return
    P=frozenset(matchings(n,E))
    if union(P)!=(1<<m)-1:return
    U=(1<<n)-1
    stats['graphs']+=1
    C={s:cut(E,s) for s in shores(n)}
    single={}
    for s,c in C.items():
        J=frozenset(M for M in P if cross(c,M)==1)
        if union(J)==(1<<m)-1:single[s]=J
    faces={P}
    for J in set(single.values()):
        faces.update({F&J for F in faces if union(F&J)==(1<<m)-1})
    T={F:frozenset(s for s,J in single.items() if F<=J) for F in faces}
    dim={F:irank(F,m)-1 for F in faces}
    choices={F:list(maximal(T[F])) for F in faces}
    stats['faces']+=len(faces)
    D=[cut(E,1<<v) for v in range(n)]
    for F in faces:
        if any(not lam(s,t) for s,t in combinations(T[F],2)):stats['crossing_faces']+=1
        covers=[H for H in faces if F<H and not any(F<J<H for J in faces)]
        assert all(dim[H]==dim[F]+1 for H in covers)
        stats['covers']+=len(covers)
        rays=[]
        for L in choices[F]:
            assert irank(D+[C[s] for s in L],m)==m-dim[F]
            seen=set()
            for H in covers:
                marked=frozenset(set(L)-T[H])
                assert pathcheck(U,L,marked) and marked not in seen
                seen.add(marked)
                stats['paths']+=1
                stats['longest']=max(stats['longest'],len(marked))
        for H in covers:
            change=T[F]-T[H]
            values={tuple(cross(M,C[s]) for M in sorted(H)) for s in change}
            assert len(values)==1
            jump=(min(t for t in next(iter(values)) if t>1)-1)//2
            assert jump in (1,2)
            stats['jump2']+=int(jump==2)
            rays.append(change)
            for B in choices[H]:
                loc=[]
                for parts in groups_of_vertices(U,B):
                    k=len(parts)
                    E1,visible=block(parts,E)
                    H1={M&visible for M in H}
                    F1={M&visible for M in F}
                    assert H1==set(matchings(k,E1))
                    assert union(F1)==visible
                    eq=[cut(E1,s) for s in shores(k) if all(cross(cut(E1,s),M)==1 for M in F1)]
                    assert F1=={M for M in H1 if all(cross(a,M)==1 for a in eq)}
                    if F1!=H1:
                        assert irank(H1,m)-irank(F1,m)==1
                        if jump==2:
                            clean={tuple(sorted(e)) for e in E1 if e[0]!=e[1]}
                            assert len(clean)==15 and k==10
                            N=[{a+b-x for a,b in clean if x==a or x==b} for x in range(k)]
                            assert all(len(v)==3 for v in N)
                            assert all(len(N[x]&N[y])==int(y not in N[x]) for x,y in combinations(range(k),2))
                    loc.append((F1!=H1,parts,E1))
                assert sum(t for t,_,_ in loc)==1
                for s in T[F]:
                    cuts=[]
                    for active,parts,E1 in loc:
                        X=bits(j for j,t in enumerate(parts) if (s&t).bit_count()%2)
                        cuts.append(cut(E1,X))
                        assert (1<X.bit_count()<len(parts)-1)==(active and s in change)
                    for M in H:
                        assert cross(C[s],M)-1==sum(cross(c,M)-1 for c in cuts)
                        stats['projection_equations']+=1
        for M in P:
            z={s:cross(C[s],M)//2 for s in T[F]}
            while any(z.values()):
                R=next((r for r in rays if all(z[s]>0 for s in r)),None)
                assert R is not None
                for s in R:z[s]-=1
                stats['ray_subtractions']+=1

def main():
    # Enumerate every labelled matching-covered simple graph of order six
    # as a union of perfect matchings of K6.
    pairs=list(combinations(range(6),2))
    masks={0}
    for M in matchings(6,pairs):masks|={m|M for m in masks}
    for m in sorted(masks):
        if m:audit(6,[pairs[i] for i in ids(m)])
    print('six',dict(stats),flush=True)
    stats.clear()
    for E,n in [(EXP,12),(PET,10),(EIGHT,8),(EXP+[EXP[0]],12),(PET+[PET[5]],10)]:
        audit(n,E)
    # All choices of triangle chains and sibling expansions from K4 to 10 vertices.
    def triangles(E,n):
        if n==10:
            audit(n,E)
            return
        for v in range(n):
            repl=iter([v,n,n+1])
            F=[tuple(next(repl) if w==v else w for w in pair) for pair in E]
            triangles(F+[(v,n),(v,n+1),(n,n+1)],n+2)
    triangles(list(combinations(range(4),2)),4)
    rng=Random(43387)
    for n in [8,10,12]:
        for _ in range(90):
            E=set()
            for j in range(rng.randrange(3,6)):
                order=list(range(n))
                rng.shuffle(order)
                E.update(tuple(sorted(t)) for t in zip(order[::2],order[1::2]))
            audit(n,sorted(E))
    print('targeted and sample',dict(stats))
if __name__=='__main__':main()
