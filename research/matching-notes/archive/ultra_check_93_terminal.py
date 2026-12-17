"""Round 93. All simple four-block graphs by bit-sliced truth tables."""
from itertools import combinations, product


def requirements(nodes):
    if not nodes:
        yield ()
        return
    i=nodes[0]
    for j in nodes[1:]:
        if i//2==j//2:
            continue
        for x in requirements(tuple(q for q in nodes if q!=i and q!=j)):
            yield ((i,j),)+x


def test():
    # Graph index has 24 bits. Bit j of truth table p is true if graph j
    # contains the p-th edge.
    pairs=list(combinations(range(4),2))
    edges=[(2*i+a,2*j+b) for i,j in pairs for a,b in product(range(2),repeat=2)]
    flags={}
    for p,e in enumerate(edges):
        if p<3:
            data=bytes([(170,204,240)[p]])*(1<<21)
        else:
            d=1<<(p-3)
            data=(bytes(d)+b"\xff"*d)*(1<<(23-p))
        flags[e]=int.from_bytes(data,"little")
    def allowed(groups):
        mask=0
        for matching in requirements(tuple(2*i+p for i in groups for p in range(2))):
            sign=-1
            for e in matching:
                sign &= flags[e]
            mask |= sign
        return mask
    viable=-1
    for triple in combinations(range(4),3):
        viable &= allowed(triple)
    print("four blocks with every triple perfect",viable.bit_count())
    viable &= ~allowed(range(4))
    print("and all four together have no PM",viable.bit_count())
    assert viable==0


if __name__=="__main__":
    test()
