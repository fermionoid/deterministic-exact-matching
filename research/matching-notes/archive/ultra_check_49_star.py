"""Tests of the quantifier in star_price.md. No imports from the drafts."""
from itertools import combinations
E=[('a','1'),('1','2'),('2','3'),('3','4'),('4','b'),('5','7'),('6','8'),
   ('7','9'),('8','5'),('9','6'),('c','5'),('1','6'),('2','7'),('3','8'),('4','9'),
   ('a','b'),('a','c'),('b','c')]
V=set('abc123456789')
def cut(S):return {j for j,(x,y) in enumerate(E) if (x in S)!=(y in S)}
T,C=cut('abc'),cut('abc1234')
def vec(Q):return tuple(int(j in Q) for j in range(len(E)))
def add(*args):return tuple(map(sum,zip(*args)))
def val(b,S):return sum(b[j] for j in S)
def tag(b):return sum(b[5:10])%2
def cost(b,r):
    t=val(b,T)+val(b,C)-2*r
    assert t%2==0
    return t//2
def idx(b):return [j for j,z in enumerate(b) if z]
def main():
    rows=[vec(W) for W in combinations(range(len(E)),6) if set().union(*(set(E[j]) for j in W))==V]
    assert len(rows)==8
    A=[R for R in rows if cost(R,1)==0]
    assert len(A)==5 and min(add(*A))>0
    assert min(cost(R,1) for R in rows if tag(R))==2
    lift=[R for R in rows if val(R,T)==1]
    assert len(lift)==6
    h=(1,)*18
    assert add(h,h)==add(*lift)
    e=vec({0,2,4,6,7,10})
    o=vec({0,4,9,10,12,13})
    assert e in rows and o in rows
    assert (cost(e,1),tag(e),cost(o,1),tag(o),cost(h,3),tag(h))==(1,0,2,1,1,1)
    assert min(h)==1
    # A + h/3 + e lies in the relative interior, checked by all odd shores.
    for k in (3,5,7,9):
        for S in combinations(sorted(V-{'a'}),k):
            Q=cut(S)
            if val(add(h,e),Q)==4:
                assert all(val(R,Q)==1 for R in rows)
    terms=[abc for abc in combinations(lift,3) if add(*abc,o)==add(h,e)]
    assert terms
    print('all rows (edge IDs, triangle count, outer cut count, cost, tag)')
    for R in rows:print(idx(R),val(R,T),val(R,C),cost(R,1),tag(R))
    print('h+e=o+sum of',list(map(idx,terms[0])))
    print('g=2, costs of (e,h)=(1,1), labels (0,1), joint lattice verified')
if __name__=='__main__':main()
