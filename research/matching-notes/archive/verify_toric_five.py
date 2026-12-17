"""Check the precise homogeneous dependence of the graph from section 6."""
from itertools import combinations, combinations_with_replacement

E = [(0,4),(0,6),(0,11),(1,2),(1,3),(1,5),(2,9),(2,11),(3,6),
     (3,8),(4,6),(4,7),(5,7),(5,10),(7,9),(8,9),(8,10),(10,11)]
order = [168201,82337,43154,133730,43276,26124,70740,67940]


def main():
    assert len(E)==len(set(E))==18
    M = {sum(1<<i for i in P): P for P in combinations(range(18),6)
         if len({v for i in P for v in E[i]})==12}
    assert set(M)==set(order)
    for d in range(1,6):
        fibers={}
        for X in combinations_with_replacement(range(8),d):
            key=tuple(sorted(e for j in X for e in M[order[j]]))
            fibers.setdefault(key,[]).append(X)
        large=[L for L in fibers.values() if len(L)>1]
        assert large==([] if d<5 else [[(0,2,5,7,7),(1,3,4,4,6)]])
        print(d,len(fibers),large)
    # Omit M0 whose coefficient in the displayed relation has absolute value 1.
    rows=[sum((e in M[z]) << j for j,z in enumerate(order[1:]))
          for e in range(18)]
    mask={}
    selected=[]
    for e,row in enumerate(rows):
        while row:
            col=row.bit_length()-1
            if col not in mask:
                mask[col]=row
                selected.append(e)
                break
            row ^= mask[col]
    assert len(mask)==7
    print('independent rows on M1..M7 modulo two', selected)


if __name__ == '__main__':
    main()
