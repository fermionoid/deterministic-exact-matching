"""Additional tests of the iterative matching and isolated-SCC shortcut."""
import bip_prime as impl
from ultra_check_291_cases import verify_table,enumerate_pm


def check(n,extra,expected,pins=frozenset({0})):
    es = [(i,i,0) for i in range(n)] + extra
    c, parts = impl._inspect(es,set(range(n))-pins,7)
    assert c is None
    costs = {sum(es[i][2] for i in m)%7 for m in enumerate_pm(n,es)}
    assert costs == expected
    verify_table(n,es,7,impl._table(es,pins,parts,7),costs)
    verify_table(n,es,7,impl.residues(n,es,7,len(pins)),costs)
    print("SCCs",parts,"residues",sorted(costs))


if __name__=="__main__":
    check(6, [(0,1,1),(1,2,0),(2,0,0),(0,3,2),(4,0,0),
              (3,4,0),(4,3,0),(0,5,3),(5,0,0)],{0,1,2,3})
    # Two incoming and two outgoing preset arcs balance in the isolated
    # SCC, but the combination would leave vertex 2 without any free head.
    check(6,[(0,2,4),(1,3,1),(4,0,0),(5,1,0),
             (2,3,0),(3,4,0),(4,5,0),(5,2,0)],{0,1,4},{0,1})
    n=2000
    base=[(i,i,0) for i in range(n)]
    assert list(impl._preselect(base,set(range(n)))) == [tuple(range(n))]
    chain=[(i,j,0) for i in range(n-1) for j in (i,i+1)] + [(n-1,0,0)]
    verify_table(n,chain,2,impl.residues(n,chain,2,0),{0})
    print('direct preselection and augmenting chain passed',n)
