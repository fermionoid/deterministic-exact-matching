"""Integer checks for the tight Delta=2 examples. All labels start at 0."""
from itertools import combinations,product
from collections import Counter
def make():
    u=[1,2,3,1,2]
    A=[(i,j) for i,x in enumerate(u) for j,y in enumerate(u)if (x&y).bit_count()%2]
    T=[(0,0),(1,2),(2,1),(0,2),(1,1),(2,0)]
    # Split both degree-4 vertices in opposite shores.
    B=[(5 if i==2 and j>=3 else i,6 if j==2 and i>=3 else j) for i,j in A]
    B.extend([(2,5),(5,5),(6,2),(6,6)])
    return [e for e in B if e not in T]+T

def weights(b):
    D=set();old=[]
    def extend(v):
        d=[abs(x-y)for x,y in combinations(v,2)]+[x-y for x in v for y in old]
        if min(d,default=1)<=0 or len(set(d))!=len(d) or D.intersection(d):return False
        D.update(d);old.extend(v)
        return True
    for _ in range(14*b):
        x=max(old,default=0)+1
        while not extend([x]):x+=1
    R=[0,10,12,1,4,17]
    dif={abs(x-y) for x,y in combinations(R,2)}
    assert len(dif)==15
    for _ in range(b):
        l=1
        while any(l*d in D for d in dif):l+=1
        c=max(old)+100*l
        while not extend([c+l*r for r in R]):c+=1
    assert len(D)==len(old)*(len(old)-1)//2
    return [old[14*i:14*i+14]+old[14*b+6*i:14*b+6*i+6]for i in range(b)]

def all_pm(E):
    def gen(x,y,M):
        if x==7:
            yield M
            return
        for i,(a,d)in enumerate(E):
            if a==x and d not in y:yield from gen(x+1,y|{d},M+(i,))
    return list(gen(0,set(),()))
def top(P,w):
    for j in range(8):
        H=Counter(X for M in P for X in combinations(M,j))
        T={x:sum(w[i]for i in x)for x,v in H.items()if v%2}
        if T:
            return j,sorted(x for x,z in T.items()if z==max(T.values()))
def main():
    E=make();P=all_pm(E)
    assert len(E)==20 and len(set(E))==20
    assert max(Counter(x for e in E for x in [e[0],7+e[1]]).values())==3
    assert len(P)==16 and set().union(*map(set,P))==set(range(20))
    print('number of PM',len(P))
    for b in (1,2,3,5):
        W=weights(b)
        for w in W:
            assert top(P,w)==(3,[(14,15,16),(17,18,19)])
        if b==1:
            print('id, row, col, weight')
            for i,((x,y),u) in enumerate(zip(E,w)):print(i,x,y,u)
        rows=set();cols=set()
        for X in product((0,1),repeat=b):
            sets=[(14,15,16)if i==0 else (17,18,19)for i in X]
            rows.add(tuple(t[0] for t in sets));cols.add(tuple(t[1:]for t in sets))
        assert len(rows)==len(cols)==2**b
        print('b',b,'max',max(map(max,W)),'j',3*b,'Delta',2**b,'rank',len(rows))
if __name__=='__main__':main()

