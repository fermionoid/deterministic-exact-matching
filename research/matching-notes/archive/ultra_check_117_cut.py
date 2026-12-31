"""Check weighted sums for each canonical cut. No use of the project's reference tests."""
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
from random import Random
import first_gap as f

stats=Counter()
def parts(n):
    # Restricted growth words, in the order of template positions.
    def rec(prefix,m):
        if len(prefix)==n:
            yield prefix
        else:
            for v in range(m+2):
                yield from rec(prefix+(v,),max(v,m))
    yield from rec((),-1)

def nxt_vec(lengths):
    nxt=[]
    for h in lengths:
        a=len(nxt)
        nxt.extend(a+(j+1)%h for j in range(h))
    return tuple(nxt)

def acyclic(form,nxt,F):
    # Explicitly build both arcs, and test by Kahn's algorithm on the full graph.
    nd=set(form)|{i^1 for i in form}
    out={u:set() for u in nd}
    for i,j in enumerate(nxt):
        if i not in F:
            p,q=form[i],form[j]
            out[p].add(q)
            out[q^1].add(p^1)
    while nd:
        sinks={v for v in nd if not out[v]&nd}
        if not sinks:
            return False
        nd-=sinks
    return True

@lru_cache(None)
def winners(form,nxt):
    n=len(form)
    ans=[]
    for d in range(1,n+1):
        ans.append(next((F for F in combinations(range(n),d) if acyclic(form,nxt,F)),None))
    return tuple(ans)

def oracle(pairs,st,ordinary,ok,target,lengths):
    n=sum(lengths)
    nxt=nxt_vec(lengths)
    prev=[nxt.index(j) for j in range(n)]
    vertex=[u for a in pairs for u in a[:2]]
    side=[st[u] for u in vertex]
    aux=list(range(ordinary,len(pairs)))
    total=Counter()
    words=list(parts(n))
    def rec(w,price,marked):
        i=len(w)
        if i==n:
            if price!=target or sorted(marked)!=aux:
                return
            stats['walk images']+=1
            state=[side[a] for a in w]
            @lru_cache(None)
            def p(I):
                links=[]
                for j in I:
                    ports=w[prev[j]]^1,w[j]
                    assert side[ports[0]]^1==side[ports[1]]
                    links.append(tuple(sorted(ports,key=lambda a:side[a])))
                deleted=frozenset(vertex[u] for l in links for u in l)
                ordered=sorted(links)
                return int(len(deleted)==2*len(I) and
                           all(a[1]<b[1] for a,b in zip(ordered,ordered[1:])) and
                           ok(state[I[0]]//2,deleted))
            @lru_cache(None)
            def h(I):
                # Inverse via the block containing the first position.
                ans=p(I)
                for j in range(len(I)-1):
                    for L in combinations(I[1:],j):
                        ans-=h((I[0],)+L)*p(tuple(i for i in I[1:] if i not in L))
                return ans
            for word in words:
                blocks=[tuple(i for i,v in enumerate(word) if v==j) for j in range(max(word)+1)]
                if any(len({state[i]//2 for i in B})!=1 for B in blocks):
                    continue
                weight=1
                form=[None]*n
                for B in blocks:
                    weight*=h(B)
                    for i in B:
                        form[i]=2*B[0]+(state[i]^state[B[0]])
                if weight:
                    stats['terms']+=1
                    stats['negative']+=weight<0
                    for F in winners(tuple(form),nxt):
                        if F is not None:
                            total[F]+=weight
            return
        for arc in range(len(side)):
            if i and nxt[i-1]==i and side[w[-1]^1]^1!=side[arc]:
                continue
            if nxt[i]<=i and side[arc^1]^1!=side[(w+[arc])[nxt[i]]]:
                continue
            j=arc//2
            if j<ordinary:
                if price+pairs[j][2]<=target:
                    rec(w+[arc],price+pairs[j][2],marked)
            elif j not in marked:
                rec(w+[arc],price,marked+[j])
    rec([],0,[])
    return total

def check(pairs,st,num,target,lengths,gap=1,ok=lambda *_:True):
    n=sum(lengths)
    assert n<=len(pairs)
    expected=oracle(pairs,st,num,ok,target,lengths)
    R=f.Router(pairs,st,num,ok,target,gap)
    max_block=2*((target+(len(pairs)-num)*gap)//gap)
    old=f.cuts
    try:
        for size in range(1,n):
            cumulative=0
            for F in combinations(range(n),size):
                # Restrict only the OUTER enumeration, never the rival test.
                f.cuts=lambda n,b:(frozenset(F),)
                got=R.one_template(lengths,size,max_block)
                assert got==expected[F],(pairs,st,num,target,lengths,F,got,expected[F])
                stats['cuts']+=1
                stats['nonzero cuts']+=got!=0
                cumulative+=got
            stats['partial differs']+=cumulative!=expected[tuple(range(n))]
    finally:
        f.cuts=old
    assert R.one_template(lengths,n,max_block)==expected[tuple(range(n))]
    stats['templates']+=1

def tests():
    # Intentional repeats. At capacity 1 the 2-step template has sum 2, not divisible by 4.
    check([(0,1,2),(2,4,2)],list(range(6)),2,4,(2,),2)
    R=f.Router([(0,1,2),(2,4,2)],list(range(6)),2,lambda *_:True,4,2)
    print('partial vs full',R.one_template((2,),1,4),R.one_template((2,),2,4))
    try:
        R.table(1)
    except AssertionError:
        print('truncated table division failed as expected')
    # Same-side and opposite-side loops, forced auxiliary use, parallel edges,
    # unavailable local pairings, zero lengths, and long stretches of singleton positions.
    def ok(tag,U):
        return not (tag==0 and len(U)==2 and U=={0,1})
    for lengths in [(2,),(3,),(1,2),(4,),(2,2),(1,3),(1,1,2)]:
        n=sum(lengths)
        check([(0,2,1),(1,3,1),(0,1,1),(2,3,1)],[0,1,0,1],4,n,lengths,1,ok)
        check([(0,2,1),(1,3,1),(0,1,1),(2,3,1)],[0,1,0,1],3,n-1,lengths)
        check([(0,2,1),(1,3,1),(0,2,1),(1,3,1)],list(range(4)),4,n,lengths)
    for lengths in [(4,),(1,3),(2,2),(5,),(2,3),(1,2,2),(6,)]:
        m=sum(lengths)
        pairs=[(0,1,1)]+[(2,4,1)]*(m-1)
        check(pairs,list(range(6)),m,m,lengths)
    for n in [3,4,5]:
        pairs=[(2*i,2*((i+1)%n)+1,int(i==0)) for i in range(n)]
        check(pairs,list(range(2*n)),n,1,(n,))
    rng=Random(117)
    for _ in range(35):
        m=4
        st=[0,1,0,1,2,3,2,3]
        pairs=[tuple(rng.sample(range(8),2))+(1,) for _ in range(m)]
        num=rng.choice([3,4])
        lengths=rng.choice([(2,),(3,),(1,2),(4,),(2,2),(1,3),(1,1,2)])
        check(pairs,st,num,sum(lengths)-(m-num),lengths,1,ok)
    print(dict(stats))

if __name__=='__main__':
    tests()

