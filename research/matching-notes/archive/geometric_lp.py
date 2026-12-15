"""Search positive dependencies under x_ij=(z+q^i)^j. LP only finds candidates."""
from collections import defaultdict
from itertools import permutations,combinations
from math import comb
import highspy as hp


def shape(words):
    a={(0,0):(-1)**sum(i>j for i,j in combinations(words,2))}
    for i,j in enumerate(words):
        if not j: continue
        r=defaultdict(int)
        for (s,t),v in a.items():
            for h in range(j+1):
                r[s+h,t+i*h]+=v*comb(j,h)
        a=r
    return a


def lp(n,integer=False,limit=10,source=None,signreq=False):
    h=hp.Highs()
    for k,v in [('threads',1),('output_flag',False),('time_limit',float(limit))]:
        h.setOptionValue(k,v)
    R=defaultdict(list)
    P=list(permutations(range(n))) if source is None else list(source)
    for j,p in enumerate(P):
        h.addCol(1.,0.,1.,0,[],[])
        if integer:
            h.changeColIntegrality(j,hp.HighsVarType.kInteger)
        for z,v in shape(p).items(): R[z].append((j,v))
    h.addRow(1,hp.kHighsInf,len(P),list(range(len(P))),[1]*len(P))
    for k,row in sorted(R.items()):
        a,v=zip(*row)
        h.addRow(0,0,len(a),a,v)
    print('start',n,integer,len(P),len(R),sum(map(len,R.values())),flush=True)
    h.run()
    status=h.getModelStatus()
    print('end',n,integer,h.modelStatusToString(status),h.getObjectiveValue(),flush=True)
    if h.getSolution().value_valid:
        V=h.getSolution().col_value
        Z=[(p,v) for p,v in zip(P,V) if v>1e-7]
        print('nonzero',len(Z),sorted(Z,key=lambda x:-x[1])[:15],flush=True)
        if integer:
            v=[round(v) for v in V]
            if sum(v) and all(sum(a*v[j] for j,a in row)==0 for row in R.values()):
                print('verified',sum(v))
                return [p for p,u in zip(P,v) if u]


if __name__=='__main__':
    import sys
    for k in sys.argv[1:]: lp(abs(int(k)),int(k)<0)
