"""Merge equal keys by intersection, or retain only the extremal path edges."""
from ultra_check_31_jump import (bounds,tips,terminal,moves,oracle,exact,incident,direct,bits,
                                 combinations, product, Random, Counter)

def relax(n,E,h,t,rule,by_steps=False):
    assert rule in ('intersect','tips')
    start=(h,t,0,n,0)
    data=[{} for _ in range(n+1)]
    data[0][start]=(frozenset(),[])
    for layer in range(n+1):
        for H,(P,history) in data[layer].items():
            assert bounds(n,P)==H[2:4] and not incident(P,H[0])
            if terminal(*H[:4]):
                return data,(layer,H)
            for J,Q,z in moves(n,E,H,P):
                where=layer+1 if by_steps else J[4]
                if rule=='tips':Q=tips(n,J[2],J[3])
                prior,incoming=data[where].get(J,(Q,[]))
                data[where][J]=(prior&Q,incoming+[(layer,H,z)])
    return None

def show(ans):
    if not ans:return
    data,last=ans
    seen={}
    def visit(level,H):
        if (level,H) in seen:return
        P,ins=data[level][H]
        for L,J,z in ins:visit(L,J)
        seen[level,H]=len(seen)
        print(seen[level,H],H,sorted(P),'from',[(seen[L,J],z) for L,J,z in ins])
    visit(*last)

def projected(n,E,h,t):
    """Stronger check: allow any exact P with current bounds, size and hole at each step."""
    start=(h,t,0,n,0)
    memory={start:[]}
    todo=[start]
    for H in todo:
        u,v,l,r,s=H
        if terminal(u,v,l,r):return memory[H]
        mandatory=tips(n,l,r)
        possible=(bits(0,2*l)|bits(2*r+1,2*n))-mandatory
        possible=sorted(j for j in possible if u not in (j,j+1))
        for extra in combinations(possible,s-len(mandatory)):
            P=mandatory|set(extra)
            for J,Q,z in moves(n,E,H,P):
                if J in memory:continue
                memory[J]=memory[H]+[(H,sorted(P),z,sorted(Q))]
                todo.append(J)
    return None

def adversary():
    n=10;h=14;t=8
    E=[(6,15,1),(12,15,1),(0,7,1),(0,13,1),(1,6,0),(7,12,0),(13,20,1)]
    return n,E,h,t

def certify(case,rule):
    n,E,h,t=case
    O=oracle(n,E)
    print('instance',case,'true spectrum',Counter({j:len(O[h,j]) for j in range(n+1) if O[h,j]}))
    assert not O[h,t] and not exact(*case)
    ans=relax(*case,rule)
    assert ans and relax(*case,rule,True)
    show(ans)
    print('existential local completion',projected(*case))

def search(rule,seed,start,stop,count):
    rng=Random(seed)
    best=100
    for n in range(start,stop+1):
        candidates=list((i,j) for i,j in combinations(range(2*n+1),2) if j>i+1)
        for _ in range(count):
            E=[(i,j,rng.randrange(2)) for i,j in rng.sample(candidates,rng.randint(min(3,best),min(10,best,len(candidates))))]
            h=rng.randrange(2*n+1)
            t=rng.randrange(n+1)
            if h==2*t:continue
            args=n,E,h,t
            if not relax(*args,rule) or exact(*args) or not relax(*args,rule,True):continue
            for e in E[:]:
                small=E.copy();small.remove(e)
                if relax(n,small,h,t,rule) and relax(n,small,h,t,rule,True):E=small
            if len(E)<best:
                best=len(E)
                certify((n,E,h,t),rule)
                print(rule,'best',best,flush=True)
        print('done',n,rule,flush=True)
        if best<100:break

if __name__=='__main__':
    for n in (6,7,9):
        a,d=(5,n-3) if n!=9 else (7,5)
        E=[(2,2*d+1,1),(4,2*d+1,1),(0,3,1),(0,5,1),(a,2*n,1)]
        case=(n,E,2*d,d+1)
        certify(case,'intersect')
        assert relax(*case,'tips')
        if n>=7:assert projected(*case)
        if n==9:
            for i in (0,1):
                assert len({v for j in [i,i+2,4] for v in E[j][:2]})==6
    for case in [(4,[(3,8,0),(0,5,0)],6,2),(4,[(5,7,1),(2,8,0),(3,6,1)],2,2)]:
        certify(case,'tips')
        assert not relax(*case,'intersect')
    assert projected(*case)
    for rule in ('intersect','tips'):
        certify(adversary(),rule)
    assert projected(*adversary())
