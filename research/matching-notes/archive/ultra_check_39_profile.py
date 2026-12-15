from ultra_check_39_generate import *
@lru_cache(None)
def evenparts(U):
    if not U:return [()]
    ans=[]
    S=U
    while S:
        if S&U&-U and S.bit_count()%2==0:
            for rest in evenparts(U^S):ans.append((S,)+rest)
        S=(S-1)&U
    return ans

def project(A):
    n,H,P,_,_=A
    Good=defaultdict(list)
    for S in range(1<<len(P)):
        if S.bit_count()%2:continue
        ports=[p for i,p in enumerate(P) if S>>i&1]
        for M in range(1<<len(H)):
            seq=tuple(sorted(ports+[v for j,e in enumerate(H) if M>>j&1 for v in e]))
            if alternating(seq):Good[S].append(M)
    @lru_cache(None)
    def closes(X):
        return not X or any(M&X&-X and (X&M)==M and closes(X^M) for M in Good[0])
    @lru_cache(None)
    def fit(X,groups):
        if not groups:return closes(X)
        return any(M&X==M and fit(X^M,groups[1:]) for M in Good[groups[0]])
    full=(1<<len(H))-1
    G=evenparts((1<<len(P))-1)
    if any(M!=full and closes(full^M) for M in Good[G[0][0]]):return None
    return frozenset(tuple(sorted(parts)) for parts in G[1:] if fit(full,parts))

def image(G,S):
    def apply(x):
        return sum(1<<S[i] for i in range(len(S)) if (x>>i)&1)
    return tuple(sorted(apply(x) for x in G))

def profile_scan(k,maxn):
    grouped={};classes={}
    perms=tuple(permutations(range(k)))
    for n in range(k,maxn+1,2):
        counts=Counter()
        for A in sides(n,k):
            profile=project(A)
            if profile is None:continue
            counts[len(profile)]+=1
            if profile in grouped:continue
            classes[profile]=A
            for S in perms:
                grouped[frozenset(image(P,S) for P in profile)]=(profile,S)
        print(k,n,'sizes',counts,'new total classes',len(classes), 'labelled',len(grouped),flush=True)
        for F,A in classes.items():
            for G,(J,S) in grouped.items():
                if not F&G:
                    B=classes[J]
                    inv=tuple(S.index(i) for i in range(k))
                    print('FOUND',A[:3],B[:3],inv,flush=True)
                    assert solve(A,B,inv)==None
                    return
    print('none')
    for F,A in sorted(classes.items(),key=lambda x:len(x[0]))[:10]:
        print('size, A, signature',len(F),A[:3],sorted(F))
if __name__=='__main__':
    import sys
    profile_scan(*map(int,sys.argv[1:]))
