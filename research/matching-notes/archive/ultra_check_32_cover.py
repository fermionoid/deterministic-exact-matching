"""Cyclic interval reconstruction without supplying the deleted Y edges to the merging step."""
from ultra_check_32_cycles import example, analyze, ring
from itertools import combinations
from collections import Counter

def components(support,F):
    left=set(F)
    while left:
        e=left.pop()
        group={e}
        todo=[e]
        while todo:
            e=todo.pop()
            incident={j for j in left if support[j]&support[e]}
            left-=incident
            group.update(incident)
            todo.extend(incident)
        yield group

def audit(n,stat):
    # One common edge off the cycle to catch accidental deletion of common matching support.
    E=ring(n,0,[])+[(2*n,2*n+1,0,0)]
    support=[set(e[:2]) for e in E]
    X=frozenset(range(n))|{2*n}
    Y=frozenset(range(n,2*n+1))
    circle=set(range(n))
    arcs=[]
    for i in range(n):
        P=X
        covered=set()
        for d in range(n-1):
            j=(i+d)%n
            P=P-{j}
            covered=covered|{j}
            if d:P=P|{n+(j-1)%n}
            arcs.append((covered,P))
    for (I,P),(J,Q) in combinations(arcs,2):
        if I|J!=circle:continue
        first=P^Y;second=Q^Y
        common=first&second
        assert all(n<=e<2*n for e in common)
        if not I&J:
            assert len(common)==2
            assert set().union(*(support[e] for e in (P^X))).isdisjoint(
                   set().union(*(support[e] for e in (Q^X))))
            Z=P^Q^X
            assert Z<=Y and len(Y-Z)==2
            stat['complementary']+=1
            continue
        assert len(common)<=1
        groups=list(components(support,P^Q))
        assert len(groups)==2
        assert all(any(A^g==Y-common for g in groups) for A in (P,Q))
        assert len(Y-(Y-common))==len(common)
        if not common:
            assert set().union(*(support[e] for e in first)).isdisjoint(
                   set().union(*(support[e] for e in second)))
        stat['one missing' if common else 'separated']+=1

def closure(n,data):
    ok=set()
    for length in range(1,n+1):
        for i in range(n):
            P,choices,better=data[i,length]
            if better:continue
            if P==choices[0] or any((i,a) in ok and ((i+length-b)%n,b) in ok
                        for a in range(1,length) for b in range(1,length) if a+b>=length):
                ok.add((i,length))
    full=sum(l==n for i,l in ok)
    U=[{(i+t)%n for t in range(l)} for i,l in ok if l<n]
    covers=sum(len(I|J)==n for I,J in combinations(U,2))
    return full,covers

if __name__=='__main__':
    stat=Counter()
    for n in range(1,19):audit(n,stat)
    print('pairs n=1..18',dict(stat))
    for name in ('D','Dpair','E','Eplus'):
        n,E=example(name)
        data=analyze(n,E)
        a,b=closure(n,data)
        assert a>0
        print(name,'reachable full intervals',a,'proper pairs covering circle',b)
