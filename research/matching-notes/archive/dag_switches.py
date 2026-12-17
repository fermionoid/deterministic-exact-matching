"""Check all supported subsets in the two-layer DAG by ordinary assignment DP."""
from diag_path_search import profile


def test(m):
    assert m%2==0 and m>=4
    out=[{i} for i in range(2*m)]
    red=[]
    for j in range(m):
        out[j].add(m+j)
        q=(j%2)*m
        out[j+q].add((j+1)%m+q)
        red.append((m+(j+1)%m,j))
    val=profile(out,2*m,red)
    sizes=set()
    for s in range(1<<m):
        possible=bool(val>>s&1)
        expect=s==(1<<m)-1 or all((s>>i)&3!=3 for i in range(0,m,2))
        if possible!=expect:
            raise AssertionError((m,s,possible,expect))
        if possible:
            sizes.add(s.bit_count())
    print(m,val.bit_count(),sorted(sizes),flush=True)


if __name__=='__main__':
    for m in range(4,14,2):
        test(m)
