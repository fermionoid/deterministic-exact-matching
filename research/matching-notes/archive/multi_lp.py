from multi_strand import *
import highspy as hs

def all_rows(E,adj):
    R=sum(E,[])
    ctr=len(R)
    assert ctr==len(adj)
    lookup=[[(i^1,None,0)]for i in range(ctr)]
    for t,(x,y,f) in enumerate(R):
        lookup[x].append((y,t,f))
        lookup[y].append((x,t,f))
    def solve(m,mask,k):
        if not m:
            yield (mask,k)
            return
        # starts with lowest index. try shortcut by forcing degree one
        i=(m&-m).bit_length()-1
        for j,t,f in lookup[i]:
            if (m>>j)&1:
                n=m^(1<<i)^(1<<j)
                if t is None:yield from solve(n,mask,k)
                else:yield from solve(n,mask|(1<<t),k^f)
    yield from solve((1<<ctr)-1,0,0)

def lp(n,A,H=None,all=False,verbose=False):
    E,adj=link_data(n,A)
    R=sum(E,[])
    rows=list(all_rows(E,adj))
    I=[list(range(i*len(E[0]),(i+1)*len(E[0]))) for i in range(n)]
    poss=[]
    neg=[(0,-1)]
    for tag in H if H is not None else range(1,2<<len(A[2]),2):
        h=hs.Highs()
        h.setOptionValue('output_flag',False)
        h.setOptionValue('threads',1)
        for _ in R:h.addCol(0,-hs.kHighsInf,hs.kHighsInf,0,[],[])
        for idx in I:h.addRow(-hs.kHighsInf,-1,len(idx),idx,[1]*len(idx))
        for mask,k in rows:
            if not mask or (bin(tag&k).count('1')%2):continue
            idx=[]
            while mask:
                v=mask&-mask
                idx.append(v.bit_length()-1)
                mask^=v
            h.addRow(0 if not all else 1,hs.kHighsInf,len(idx),idx,[1]*len(idx))
        h.run()
        if h.getModelStatus()==hs.HighsModelStatus.kOptimal:
            poss.append(tag)
            if verbose:
                print(len(rows),tag,h.getSolution().col_value)
        else:assert h.getModelStatus()==hs.HighsModelStatus.kInfeasible
    return poss

if __name__=="__main__":
    import sys
    S={A:None for A in arrangements(2) if pred(4,A)!='yes'}
    for n in map(int,sys.argv[1:]):
        S={A:t for A,y in S.items() for t in [lp(n,A,y)] if t}
        print(n,len(S),sum(map(len,S.values())),flush=True)
        for A,tag in list(S.items())[:2]:print(A,tag,flush=True)
