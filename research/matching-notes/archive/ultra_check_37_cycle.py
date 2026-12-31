"""Brute optimum check, including a one-line in-memory relaxation of tree_cycle.solve."""
from collections import Counter
from itertools import product
import inspect,random
import tree_cycle as tc

def all_pm(n,E):
    at=[[] for _ in range(n)]
    for j,(u,v,w,t) in enumerate(E):
        at[u].append((v,j));at[v].append((u,j))
    def go(verts):
        if not verts:
            yield ()
            return
        x=min(verts)
        for y,i in at[x]:
            if y in verts:
                for M in go(verts-{x,y}):yield (i,)+M
    return list(go(set(range(n))))

def val(E,M):
    return sum(E[i][2] for i in M),sum(E[i][3] for i in M)%2

def crossing_tree(n,E,M):
    T=[sorted(E[i][:2]) for i in M if (E[i][0]-E[i][1])%n not in (1,n-1)]
    if not T:return True
    comps=[{i} for i in range(len(T))]
    for i,(a,b) in enumerate(T):
        for j,(c,d) in enumerate(T[:i]):
            if (a<c<b)!=(a<d<b):
                A=next(P for P in comps if i in P)
                B=next(P for P in comps if j in P)
                if A==B:return False
                A.update(B);comps.remove(B)
    return len(comps)==1

def optimum(E,pm):
    out={}
    for M in pm:
        w,p=val(E,M)
        if p not in out or w<out[p]:out[p]=w
    return out

def check(n,E,C,pm=None,verify=True,fn=tc.solve,expected=None):
    if pm is None:pm=all_pm(n,E)
    if expected is None:expected=optimum(E,pm)
    got=fn(n,E,C,verify=verify)
    for p,(w,L) in got.items():
        assert sorted(i for j in L for i in E[j][:2])==list(range(n))
        assert val(E,L)==(w,p)
    assert {p:w for p,(w,L) in got.items()}==expected,(n,E,C,expected,got)
    return got

def relaxed():
    src=inspect.getsource(tc.solve)
    line="if c!=base:raise ValueError('different costs on cycle')"
    assert src.count(line)==1
    scope=vars(tc).copy()
    exec(src.replace(line,'pass'),scope)
    return scope['solve']

def six(L):
    return [(i,(i+1)%6,L*(i%2),0) for i in range(6)]+[(i,i+3,1,int(i==0)) for i in range(3)]

def attack():
    fn=relaxed()
    for L in (3,100,2**250):
        E=six(L);pm=all_pm(6,E)
        C=list(range(6))
        assert len(pm)==6
        assert optimum(E,pm)=={0:0,1:3}
        try:tc.solve(6,E,C,verify=False)
        except ValueError as ex:assert 'different costs' in str(ex)
        else:raise AssertionError('expected rejection')
        got=check(6,E,C,pm,True,fn,{0:0,1:L+1})
        print('relaxed',L,'target costs',sorted((val(E,M)[0],sorted(M)) for M in pm if val(E,M)[1]),'DP',got)
    # If the loop also skips the optimality check this tied-cycle example is unsafe.
    E=[(a,b,0,t) for a,b,_,t in six(3)[:6]]+[(i,i+3,-1,int(i==0)) for i in range(3)]
    try:tc.solve(6,E,C)
    except ValueError as ex:assert 'globally minimum' in str(ex)
    else:raise AssertionError('expected rejection')
    assert optimum(E,all_pm(6,E))=={0:-1,1:-3}
    print('tied but not optimal',check(6,E,C,verify=False,expected={0:-1,1:-1}))

def random_instance(n,R,valid):
    potentials=[R.randint(-100,100) for _ in range(n)]
    if R.randrange(4)==0:
        potentials[0]=2**521;potentials[1]=-(2**523)
    slope=R.randrange(-30,31)
    raw=[(i,(i+1)%n,0) for i in range(n)]
    for _ in range(R.randrange(1,2*n+1)):
        a,b=R.sample(range(n),2)
        cost=R.choice([0,0,0,1,2,3,5,17]) if valid else R.randint(-8,10)
        if a%2==b%2:cost+=(slope if a%2==0 else -slope)
        raw.append((a,b,cost))
    E=[(a,b,c+potentials[a]+potentials[b],R.randrange(2)) for a,b,c in raw]
    if not valid or R.randrange(5):
        a,b,c,t=E[0]
        E[0]=(a,b,c,sum(x[3] for x in E[1:n])%2)
    order=list(range(len(E)));R.shuffle(order)
    E=[E[i] if R.randrange(2) else (E[i][1],E[i][0],*E[i][2:]) for i in order]
    return E,[order.index(i) for i in range(n)]

def test():
    R=random.Random(3701)
    stats=Counter()
    for n in (2,4,6,8,10,12):
        for valid in (True,False):
            for j in range(100 if valid else 40):
                E,C=random_instance(n,R,valid)
                P=all_pm(n,E)
                opt=optimum(E,P)
                if valid:
                    assert val(E,C[::2])[0]==val(E,C[1::2])[0]==min(opt.values())
                    check(n,E,C,P,True)
                    stats['promise_checked']+=1
                else:
                    tree=optimum(E,(M for M in P if crossing_tree(n,E,M)))
                    assert set(tree)==set(opt)
                    check(n,E,C,P,False,expected=tree)
                    stats['grammar_checked']+=1
                    if tree!=opt:stats['gap_outside_promise']+=1
    print(dict(stats))
    # All binary labelings of the simple six-vertex complete graph, all costs zero.
    E=[(i,(i+1)%6) for i in range(6)]+[(i,j) for i in range(6) for j in range(i+2,6) if (i,j)!=(0,5)]
    C=list(range(6))
    P=all_pm(6,[(i,j,0,0) for i,j in E])
    assert len(P)==15
    for bits in product((0,1),repeat=len(E)):
        X=[(i,j,0,t) for (i,j),t in zip(E,bits)]
        check(6,X,C,P,False)
    print('K6 all zero costs',2**len(E))

if __name__=='__main__':
    attack()
    test()
