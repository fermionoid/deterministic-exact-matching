"""Independent finite check. Relabel one original PM and requested pairs to diagonals separately."""
import itertools

def pm(masks, C):
    if not masks:
        return not C
    e = masks[0] & C
    while e:
        b=e&-e
        if pm(masks[1:], C^b): return True
        e-=b
    return False

def check(n):
    # First use the requested FULL PAIRING as diagonal; arbitrary subset of it may be designated.
    # Generate matching-covered connected graphs as unions of permutations.
    perms=[sum(1<<(n*i+j) for i,j in enumerate(p)) for p in itertools.permutations(range(n))]
    N=1<<n
    full=N-1
    pair=[b for b in range(1,N) if b&(b-1) and (b&(b-1))&((b&(b-1))-1)==0]
    C=[0]*6
    cases=set()
    for x in range(1<<(n*n)):
        rows=[(x>>(n*i))&full for i in range(n)]
        if n>1 and any((v&(v-1))==0 for v in rows):continue
        A=0
        for p in perms:
            if x&p==p:A|=p
        if not A or A!=x:continue
        reach=rows[0]
        for _ in range(n):
            for v in rows:
                if reach&v:reach|=v
        if reach!=full:continue
        C[0]+=1
        feas={s for s in range(N) if pm([rows[i] for i in range(n) if not s>>i&1],full^s)}
        for U in range(1,N):
            if any((1<<i) not in feas for i in range(n) if U>>i&1):continue
            if any((s&U)==s and s in feas for s in pair):continue
            C[1]+=1
            assert all(s.bit_count()%2 for s in feas if s and s&U==s)
            C[2]+=int(U.bit_count()>=3)
            C[3]+=int(U.bit_count()>=4)
            C[4]+=int(U.bit_count()>=3 and U in feas)
            # Evaluate the exact Schur pivot after canceling f, no field sampling:
            # over R/(f), any nonzero two-entry Z_ij corresponds to feasible {a,i,j}.
            for a in range(n):
                if not U>>a&1:continue
                C[5]+=1
                for p in pair:
                    if p>>a&1 or p&U!=p:continue
                    if p|1<<a in feas: cases.add((n,U.bit_count(),(p|1<<a).bit_count()))
    print(n,*C,sorted(cases))
for n in range(1,5):check(n)

