"""Original-label checks. Reuse only this reviewer's round 18 graph and counting DP."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, comb
from pathlib import Path
import re
from ultra_check_18_verify import graph, truth, orbits, all_sets, balanced

if not __debug__:
    raise RuntimeError("Run without -O")
ROOT=Path(__file__).resolve().parent
CASES=[
    (20,9,'moment_extra.txt',98323612678245631226335682621644800,True),
    (16,5,'moment_missing.txt',147675970299312000000000,False),
    (16,5,'hole_count_missing.txt',1011018579653311869302,False),
    (18,7,'hole_count_extra.txt',10**33,True),
]


def read(case,key,E):
    m,s,file,D,add=case
    lines=(ROOT/file).read_text(encoding='ascii').splitlines()
    if file!='hole_count_extra.txt':
        assert lines.pop(0)=='scale '+str(D)
    raw=defaultdict(dict)
    for line in lines:
        assert re.fullmatch(r'(?:-|[0-9]+(?:,[0-9]+){1,3}) (?:0|[1-9][0-9]*) [1-9][0-9]*',line)
        u,t,x=line.split()
        U=tuple(map(int,u.split(','))) if u!='-' else ()
        assert u=='-' or u==','.join(map(str,U))
        assert len(U) in (0,2,4) and U==tuple(sorted(set(U)))
        assert key[U]==U and balanced(U,m)
        assert len(U)!=4 or any(e in E for e in combinations(U,2))
        assert 0<=int(t)<=m-len(U)//2 and int(t) not in raw[U]
        raw[U][int(t)]=int(x)
    print(file,'scale',D,'bits',D.bit_length(),'gcd',gcd(D,*(x for row in raw.values() for x in row.values())))
    print('orbits, entries by size',[(q,sum(len(u)==q for u in raw),sum(len(r) for u,r in raw.items() if len(u)==q)) for q in [0,2,4]],flush=True)
    return dict(raw)


def table(case,E,true,key):
    m,s,file,D,add=case
    raw=read(case,key,E)
    z={}
    count=Counter()
    empty=(0,)*(m+1)
    used=set()
    for U in all_sets(m):
        if not balanced(U,m):
            count['unbalanced']+=1
            assert U not in true
            z[U]=empty
            continue
        count['balanced']+=1
        T=true[U]
        src=raw.get(key[U],{})
        free=len(U)==4 and not any(e in E for e in combinations(U,2))
        if free:
            count['free']+=1
            assert not src
        else:
            used.add(key[U])
        if src:
            count['listed_rows']+=1
            count['expanded']+=len(src)
        w=tuple(src.get(t,0) for t in range(m+1))
        if add or free:
            R=tuple(b+D*a for a,b in zip(T,w))
        else:
            R=w
        z[U]=R
        if not any(T):
            assert not any(R)
            count['no_match']+=1
            continue
        a=next(t for t,v in enumerate(T) if v)
        b=max(t for t,v in enumerate(T) if v)
        assert 0<=a<=b<=m-len(U)//2
        assert R[a]==D*T[a] and R[b]==D*T[b]
        count['end_checks']+=1+int(a!=b)
        if free:
            assert all(D*t==r for t,r in zip(T,R))
        cap=D*len(E)**(m-len(U)//2)
        count['cap_bits']=max(count['cap_bits'],cap.bit_length())
        for t,v in enumerate(R):
            assert 0<=v<=cap and (a<=t<=b or v==0)
            assert not T[t] or (sum(U)+t)%2==0
            if add and w[t]:
                assert not T[t] and (sum(U)+t)%2==1 and a<t<b
                count['strictly_internal_wrong_parity']+=1
            count['zeroed']+=int(T[t]>0 and not v)
            count['introduced']+=int(v>0 and not T[t])
            count['fractional']+=int(v%D!=0)
            count['wrong_parity']+=int(bool(v) and (sum(U)+t)%2!=0)
            count['full_bits']=max(count['full_bits'],v.bit_length())
    assert count['balanced']==1+m*m+comb(m,2)**2
    if add:
        assert count['expanded']==count['strictly_internal_wrong_parity']==count['introduced']
    assert count['end_checks']==2*count['balanced']
    print('tables',dict(count),'constrained orbits',len(used),'unlisted',len(used-set(raw)),flush=True)
    return z


def check_equations(m,E,z):
    count=Counter()
    reached=set()
    for U in [()]+list(combinations(range(2*m),2)):
        live=set(range(2*m))-set(U)
        r=m-len(U)//2
        inc={v:[0]*(m+1) for v in live}
        red=[0]*(m+1)
        blue=[0]*(m+1)
        for (i,j),c in E.items():
            if i in U or j in U:
                continue
            W=tuple(sorted((*U,i,j)))
            reached.add(W)
            assert not any(z[W][r:])
            color=red if c else blue
            for t,value in enumerate(z[W][:r],c):
                inc[i][t]+=value
                inc[j][t]+=value
                color[t]+=value
        tag='balanced' if balanced(U,m) else 'unbalanced'
        for v,R in inc.items():
            assert tuple(R)==z[U],(U,v,R,z[U])
            count['vertex_'+tag]+=m+1
        for t,val in enumerate(z[U]):
            assert red[t]==t*val and blue[t]==(r-t)*val,(U,t,val,red[t],blue[t])
            count['red_'+tag]+=1
            count['bits']=max(count['bits'],red[t].bit_length(),blue[t].bit_length(),val.bit_length())
    for U in z:
        if U:
            assert (U in reached)==any(e in E for e in combinations(U,2))
    assert count['vertex_balanced']+count['red_balanced']==(1+2*m+(2*m-1)*m*m)*(m+1)
    return dict(count)


def matrix(m,E,z,t):
    rows=list(E)
    G=[]
    for e in rows:
        row=[]
        for f in rows:
            if f==e:
                U=e
                q=t-E[e]
            elif len(set(e+f))==4:
                U=tuple(sorted(e+f))
                q=t-E[e]-E[f]
            else:
                row.append(0)
                continue
            row.append(z[U][q] if 0<=q<=m else 0)
        G.append(row)
    return G


def normalizations(m,E,z):
    edges=list(E)
    stars=[[i for i,e in enumerate(edges) if v in e] for v in range(2*m)]
    red=[i for i,e in enumerate(edges) if E[e]]
    for t,root in enumerate(z[()]):
        G=matrix(m,E,z,t)
        d=[G[i][i] for i in range(4*m)]
        assert all(sum(d[i] for i in J)==root for J in stars)
        assert sum(d)==m*root and sum(d[i] for i in red)==t*root
        for i,row in enumerate(G):
            assert 0<=d[i]<=root
            assert sum(row)==m*d[i] and sum(row[j] for j in red)==t*d[i]
            assert all(sum(row[j] for j in J)==d[i] for J in stars)
            for j,h in enumerate(row):
                assert h==G[j][i]
                assert max(0,d[i]+d[j]-root)<=h<=min(d[i],d[j])
        if not root:
            assert all(not any(row) for row in G)


def run():
    saved=None
    for case in CASES:
        m,s,file,D,add=case
        E,adj=graph(m,s)
        if m==16 and saved:
            true,key=saved
        else:
            true,work=truth(m,adj)
            key=orbits(m,E,true)
            print('m',m,'truth root',true[()],'sum',sum(true[()]),'DP states',work,flush=True)
            if m==16:
                saved=(true,key)
        z=table(case,E,true,key)
        print('equations',check_equations(m,E,z),flush=True)
        normalizations(m,E,z)
        if file=='moment_missing.txt':
            assert true[()][8]==7280 and z[()][8]==0
        elif file=='moment_extra.txt':
            assert not true[()][9] and z[()][9]==10*D
        print('root numerator',z[()],'normalizations OK',flush=True)


if __name__=='__main__':
    run()
