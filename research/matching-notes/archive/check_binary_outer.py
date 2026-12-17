from check_binary_middle import Counter, combinations_with_replacement, affine_rank, xor, rng, brute
from binary_middle import through_first_layer, paired

cnt = Counter()


def check(x,targets):
    d = affine_rank(x)
    m = len(x)
    if d<2 or m<2*d-2 or m==2*d-2 and not xor(x):
        return
    for k in sorted(set([d-1,m-d+1])):
        vals = brute(x,k)
        cnt['sets']+=1
        for y in targets:
            sol=through_first_layer(x,k,y)
            assert (sol is not None)==(y in vals),(x,k,y,sol)
            if sol is not None:
                assert len(sol)==len(set(sol))==k and xor(x[j] for j in sol)==y
                cnt['yes']+=1
            else:
                cnt['no']+=1


def test():
    x=(0,1,4,6,3,7)
    sol=through_first_layer(x,2,2)
    assert len(sol)==2 and xor(x[i] for i in sol)==2
    for a in (2,3):
        for m in range(3,10):
            for x in combinations_with_replacement(range(1<<a),m):
                check(x,range(1<<a))
    print('exhaustive',cnt,flush=True)
    for d in range(4,13):
        for i in range(170):
            m=2*d-1+(i%7)
            x=[rng.randrange(1<<d) for _ in range(m)]
            if m==2*d and i&1:
                x[-1]=xor(x[:-1])
            check(x,[rng.randrange(1<<d) for _ in range(5)])
    print('random',cnt,flush=True)
    for d in range(4,12):
        for h in range(65):
            adj=[0]*d
            for i in range(d):
                for j in range(i):
                    t=rng.randrange(3)
                    if t==1: adj[i]|=1<<j
                    if t==2: adj[j]|=1<<i
            x=[a for i,u in enumerate(adj) for a in (u,u^(1<<i))]
            x+=[0]+[rng.randrange(1<<d) for _ in range(h%4)]
            y=xor(adj)^((1<<d)-1)
            check(x,[y,y^xor(x)])
    print('structured',cnt,flush=True)
    for d in range(4,14):
        for i in range(100):
            x=[rng.randrange(1<<d) for _ in range(2*d-2)]
            check(x,[rng.randrange(1<<d) for _ in range(5)])
    print('critical',cnt)

if __name__=='__main__':
    test()
