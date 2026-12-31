"""Check the stronger all-witness reading on a simple bipartite 4-cycle."""
from ultra_check_256_exact import insert,elim,exp,pair_Schur,principal_null
def circuit(neg,mark):
    # Ports 2i,2i+1 represent the ith edge from left to right.
    # Edges 0,1 form one perfect matching, 2,3 the other.
    # At the vertices the channel pairs are (0,4),(2,6),(1,7),(3,5).
    # Then switch groups (0,2),(1,3),(4,6),(5,7), then a straight layer.
    layer=[(0,4),(2,6),(1,7),(3,5),(0,2),(1,3),(4,6),(5,7),None]
    A=[{} for _ in range(80)]
    for i in range(4):insert(A,2*i,2*i+1,1)
    for i,j,e in [(0,3,-5),(2,1,5),(4,5,15),(6,7,15)]:
        insert(A,72+i,72+j,(-1 if i==0 and mark else 1)*exp(e))
    for t,pair in enumerate(layer):
        for i in range(8):
            j=(sum(pair)-i) if neg and t==6 and i in pair else i
            insert(A,8*t+i,8*(t+1)+j,1)
    components=[]
    seen=set()
    for s in range(80):
        if s in seen:continue
        stack=[s];seen.add(s)
        comp=[]
        while stack:
            v=stack.pop()
            if v<8 and v%2==0:comp.append(v//2)
            for u in A[v]:
                if u not in seen:
                    stack.append(u);seen.add(u)
        components.append(sorted(comp))
    return A,components

if __name__=='__main__':
    base=next(z for z in range(2) if not elim(circuit(False,z)[0],80)[0])
    A0=circuit(False,base)[0]
    D=[{72:1},{75:-2*A0[72][75]}]
    H=pair_Schur(A0,D,D,True)
    assert principal_null(H,[0,1])==2
    print('base',base,'H pair for marker',H)
    for neg in range(2):
        for mark in range(2):
            A,parts=circuit(neg,mark)
            null=elim(A,80)[0]
            assert len(parts)==3-neg and null==2*(mark!=base)
            print('negative-switch,reverse-marker,components,nullity:',neg,mark,parts,null)

