"""Standalone integer verifier. Reads only the two named certificates."""
from itertools import combinations
from collections import Counter,defaultdict
from fractions import Fraction
from math import comb,gcd
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError('Run without -O: certificate checks use assertions')

CASES=((16,5,8,'hole_count_missing.txt'),(18,7,9,'hole_count_extra.txt'))
ROOT=Path(__file__).resolve().parent


def graph(m,s):
    E={(i,m+(i+d)%m):d&1 for i in range(m) for d in (0,2,1,s)}
    assert len(E)==4*m
    V=range(2*m)
    adj=[{} for _ in V]
    for (i,j),c in E.items():
        assert i<m<=j and i!=j
        adj[i][j]=adj[j][i]=c
    assert all(len(row)==4 and sum(row.values())==2 for row in adj)
    reach={0}
    for _ in V:
        reach|={j for i in reach for j in adj[i]}
    assert reach==set(V)
    for d in (0,2,1,s):
        assert len({m+(i+d)%m for i in range(m)})==m
    return E,adj


def balanced(U,m):
    return 2*sum(v<m for v in U)==len(U)


def all_sets(m):
    for size in (0,2,4):
        yield from combinations(range(2*m),size)


def truth(m,adj):
    # Fix deleted LEFT vertices only. Count all injections of the other rows
    # simultaneously, indexed by the set of used right vertices.
    # Low to high digits of an integer store costs, no carry since 4**m < base.
    B=2*m+1
    mask=(1<<B)-1
    V=list(range(m))
    right=(1<<m)-1
    popcount=bytearray(bin(v).count('1') for v in range(1<<m))
    arcs=[[(1<<(v-m),c*B) for v,c in adj[i].items()] for i in V]
    ans={}
    work=0
    for d in range(3):
        for A in combinations(V,d):
            rows=[i for i in V if i not in A]
            # Mask of right vertices that cannot be hit after each row.
            expired=[right]*(len(rows)+1)
            for q in reversed(range(len(rows))):
                expired[q]=expired[q+1]
                for v,shift in arcs[rows[q]]:
                    expired[q]&=~v
            dp={0:1}
            for q,i in enumerate(rows):
                banned=expired[q+1]
                nxt={}
                work+=len(dp)
                for used,count in dp.items():
                    for v,shift in arcs[i]:
                        if used&v:
                            continue
                        new=used|v
                        if popcount[banned&~new]>d:
                            continue
                        nxt[new]=nxt.get(new,0)+(count<<shift)
                dp=nxt
            for C in combinations(V,d):
                packed=dp.get(right^sum(1<<v for v in C),0)
                U=A+tuple(v+m for v in C)
                costs=tuple((packed>>(B*t))&mask for t in range(m+1))
                assert not packed>>(B*(m-d+1)) and sum(costs)<=4**(m-d)
                assert all(not n or (sum(U)-t)%2==0 for t,n in enumerate(costs))
                ans[U]=costs
    assert len(ans)==sum(comb(m,d)**2 for d in range(3))
    return ans,work


def orbits(m,E,true):
    # Generate the actual action by BFS on original labels, no assumed orbit size.
    V=range(2*m)
    maps=([i//m*m+(i+1)%m for i in V],[(1-i//m)*m+(-i)%m for i in V])
    for p in maps:
        assert set(p)==set(V)
        assert {tuple(sorted((p[u],p[v]))):c for (u,v),c in E.items()}==E
    key={}
    for U in true:
        if U in key:
            continue
        group={U}
        bfs=[U]
        for A in bfs:
            for p in maps:
                W=tuple(sorted(p[i] for i in A))
                if W not in group:
                    group.add(W)
                    bfs.append(W)
        rep=min(group)
        for W in group:
            assert W not in key and true[W]==true[rep]
            key[W]=rep
    assert key.keys()==true.keys()
    return key


def parse(path,m,key,E):
    data=path.read_text(encoding='ascii').splitlines()
    if m==16:
        assert data.pop(0)=='scale 1011018579653311869302'
        D=1011018579653311869302
    else:
        D=10**33
    out=defaultdict(dict)
    for line in data:
        assert re.fullmatch(r'(?:-|[0-9]+(?:,[0-9]+){1,3}) (?:0|[1-9][0-9]*) [1-9][0-9]*',line),line
        code,t,N=line.split()
        U=() if code=='-' else tuple(map(int,code.split(',')))
        t,N=int(t),int(N)
        assert U==tuple(sorted(set(U))) and len(U) in (0,2,4)
        assert code=='-' or code==','.join(map(str,U))
        assert all(0<=v<2*m for v in U) and balanced(U,m) and key[U]==U
        assert 0<=t<=m-len(U)//2 and t not in out[U] and N>0
        assert len(U)!=4 or any(e in E for e in combinations(U,2))
        out[U][t]=N
    assert (len(out),len(data))==((375,2052) if m==16 else (459,1287))
    return D,dict(out)


def verify_tables(m,E,key,true,den,cert):
    stats=Counter()
    seen=defaultdict(set)
    tab={}
    zero=(0,)*(m+1)
    for U in all_sets(m):
        stats['raw'+str(len(U))]+=1
        if U not in true:
            assert not balanced(U,m)
            stats['unbalanced']+=1
            tab[U]=zero
            continue
        stats['balanced']+=1
        rep=key[U]
        seen['all'+str(len(U))].add(rep)
        T=true[U]
        data=cert.get(rep,{})
        inside=[e for e in combinations(U,2) if e in E]
        if len(U)==4:
            stats['four_internal_'+str(len(inside))]+=1
        elif len(U)==2:
            stats['pair_with_edge' if inside else 'pair_without_edge']+=1
        free=len(U)==4 and not inside
        if free:
            stats['free']+=1
            seen['free'].add(rep)
            assert not data
        else:
            seen['constrained'].add(rep)
            stats['constrained']+=1
        if not any(T):
            stats['no_PM']+=1
            assert not data
        if m==16 and not free:
            Z=tuple(data.get(t,0) for t in range(m+1))
        else:
            Z=tuple(den*T[t]+data.get(t,0) for t in range(m+1))
        tab[U]=Z
        if free:
            assert all(value==den*N for value,N in zip(Z,T))
        if data:
            stats['nonempty_rows']+=1
            stats['listed_after_expansion']+=len(data)
        if m==18:
            for t in data:
                assert T[t]==0
                stats['extra_parity_violation']+=int((t-sum(U))%2!=0)
        bounds=den*(4*m)**(m-len(U)//2)
        stats['bound_bits']=max(stats['bound_bits'],bounds.bit_length())
        if any(T):
            a=next(t for t,c in enumerate(T) if c)
            b=max(t for t,c in enumerate(T) if c)
            assert Z[a]==T[a]*den and Z[b]==T[b]*den
            stats['one_end']+=int(a==b)
            stats['compared_endpoints']+=1+int(a!=b)
        else:
            a,b=m+1,-1
        for t,(z,c) in enumerate(zip(Z,T)):
            assert 0<=z<=bounds and (a<=t<=b or z==0),(U,t,z,bounds,a,b)
            if not z and not c:
                continue
            stats['max_tab_bits']=max(stats['max_tab_bits'],z.bit_length())
            stats['max_true']=max(stats['max_true'],c)
            stats['not_integer']+=int(z%den!=0)
            stats['positive_at_zero']+=int(z>0 and c==0)
            stats['vanished']+=int(z==0 and c>0)
            stats['changed']+=int(z!=c*den)
            stats['wrong_parity']+=int(z>0 and (t-sum(U))%2!=0)
    return tab,stats,{a:len(b) for a,b in seen.items()}


def equations(m,E,adj,tab):
    counts=Counter()
    reached=set()
    V=set(range(2*m))
    for U in [()]+list(combinations(range(2*m),2)):
        live=V-set(U)
        children={}
        for (i,j),c in E.items():
            if i in live and j in live:
                W=tuple(sorted((*U,i,j)))
                children[i,j]=(c,tab[W])
                reached.add(W)
        assert len(children)==sum(len(set(adj[i])&live) for i in live)//2
        # Check at every vertex, from both sides, on the original labels.
        incident={i:[] for i in live}
        for (i,j),a in children.items():
            incident[i].append(a)
            incident[j].append(a)
        part='balanced' if balanced(U,m) else 'other'
        q=m-len(U)//2
        for t in range(m+1):
            lhs=tab[U][t]
            for i,items in incident.items():
                rhs=sum(row[t-c] for c,row in items if t>=c)
                assert rhs==lhs,('vertex',m,U,i,t,rhs,lhs)
            red=sum(row[t-1] for c,row in children.values() if c==1) if t else 0
            blue=sum(row[t] for c,row in children.values() if c==0)
            assert red==t*lhs and blue==(q-t)*lhs,('edge',m,U,t,red,blue,lhs)
            counts[part]+=len(live)+1
            counts['eq1_'+part]+=len(live)
            counts['eq2_'+part]+=1
            counts['nontrivial_lhs_'+part]+=(len(live)+int(t>0))*int(lhs>0)
            counts['max_eq_bits']=max(counts['max_eq_bits'],red.bit_length(),blue.bit_length(),lhs.bit_length())
    counts['total']=counts['balanced']+counts['other']
    assert counts['total']==(2*m+1+comb(2*m,2)*(2*m-1))*(m+1)
    assert counts['balanced']==(135473 if m==16 else 216163)
    for U in tab:
        used=U in reached
        if len(U)==4:
            assert used==any(e in E for e in combinations(U,2))
        if len(U)==2:
            assert used==(U in E)
    return counts


def run(case):
    m,s,r,name=case
    E,adj=graph(m,s)
    true,work=truth(m,adj)
    key=orbits(m,E,true)
    D,cert=parse(ROOT/name,m,key,E)
    T,stats,orbit_counts=verify_tables(m,E,key,true,D,cert)
    assert stats['compared_endpoints']==2*len(true)
    assert stats['unbalanced']==len(T)-len(true)
    assert stats['free']==(4144 if m==16 else 7983)
    assert stats['pair_without_edge']==m*(m-4)
    if m==16:
        assert stats['positive_at_zero']==0 and stats['wrong_parity']==0
    else:
        assert stats['wrong_parity']==stats['listed_after_expansion']==stats['positive_at_zero']
    checks=equations(m,E,adj,T)
    actual={U:true.get(U,(0,)*(m+1)) for U in T}
    original=equations(m,E,adj,actual)
    assert original['balanced']==checks['balanced']
    if m==16:
        assert true[()][::2]==(4,256,2176,5888,7280,4864,1792,256,16)
        assert T[()][r]==0 and true[()][r]==7280
        offsets=(0,0,0,0,1,1,1,1,1,1,1,2,0,2,0,5)
        pi=[m+(i+d)%m for i,d in enumerate(offsets)]
        assert len(set(pi))==m and sum(E[i,v] for i,v in enumerate(pi))==r
        print('right labels',pi)
    else:
        assert true[()][r]==0 and T[()][r]==67406004631113388687682098677932160>D
    print('m',m,'DP processed',work,'scale bits',D.bit_length())
    print('truth',true[()],'sum',sum(true[()]))
    print('alternative numerators',T[()])
    print('sum alternative',Fraction(sum(T[()]),D))
    print('orbits',orbit_counts)
    print('stats',dict(stats))
    print('checks',dict(checks))
    print('original',dict(original))
    print('certificate by size',[(l,sum(len(U)==l for U in cert),sum(len(A) for U,A in cert.items() if len(U)==l)) for l in (0,2,4)])
    print('gcd of raw numerators',gcd(*(n for row in cert.values() for n in row.values())))


if __name__=='__main__':
    for case in CASES:
        run(case)
