"""Verify the allowed-edge construction including strong connectivity in each cloud."""
from collections import Counter
import sys
from half_ring import build as core,HalfRing
from allowed_expander import build


def check_pm(w,M):
    assert len(M)==w.n//2
    seen = bytearray(w.n)
    total = 0
    for e in M:
        x,y,c = w.edges[e]
        assert x!=y and not seen[x] and not seen[y]
        seen[x] = seen[y] = 1
        total += c
    return total


def verify(r,sol,count,full):
    w = build(r)
    E,n = w.edges,w.n
    assert len({tuple(sorted((x,y))) for x,y,c in E})==len(E)
    assert sum((w.phi[x]^w.phi[y]^1)!=z for x,y,z in E)==1
    adj = [[[] for _ in range(n)] for bit in (0,1)]
    for x,y,z in E:
        adj[z][x].append(y)
        adj[z][y].append(x)
    assert all(len(a)+len(b)<=3 for a,b in zip(*adj))
    for z in (0,1):
        seen = bytearray(n)
        for v in range(n):
            if seen[v]:
                continue
            seen[v] = 1
            S = [v]
            for u in S:
                for y in adj[z][u]:
                    if not seen[y]:
                        seen[y] = 1
                        S.append(y)
            deg = sorted(len(adj[z][x]) for x in S)
            assert (len(S) in ((2,4) if z else (2,4,6)) and
                    (deg==[1,1]+[2]*(len(S)-2) or (not z and deg==[2]*4)))
            count['red blocks' if z else 'blue blocks'] += 1

    covered = set()
    for z in (0,1):
        for alt in (False,True):
            M = tuple(range(z,2*r.k,2))+tuple(w.modes((0,1) if z else (),alt))
            assert check_pm(w,M)==z*n//2
            covered.update(M)
            if not z and not alt:
                blue = M
    if sol is not None:
        for z in (0,1):
            for alt in (True,False):
                W = w.lift(sol,z,alt)
                assert check_pm(w,W)==w.target and w.project(W)==sol
                count['projections'] += 1
    # Each chord of the underlying unflipped ring has a support PM.
    groups = list(r.pairs)
    if 2*len(groups)<len(r.chords):
        groups.append((len(r.chords)-1,))
    for group in groups:
        M = r.complete(group)+tuple(w.modes(()))
        check_pm(w,M)
        covered.update(M)
    all_ids = range(len(w.extra))
    if not full:
        all_ids = sorted({0,1,2,len(w.extra)//2,len(w.extra)-1})
    for i in all_ids:
        M = w.release(i)
        assert check_pm(w,M)%2==1
        covered.update(M)
        count['release PMs'] += 1
    if full:
        assert len(covered)==len(E)
        count['edges proven allowed'] += len(E)

    mate = [-1]*n
    for e in blue:
        x,y,_ = E[e]
        mate[x],mate[y] = y,x
    assert all(w.cloud[x]==w.cloud[y] for x,y in enumerate(mate))
    V = [[] for _ in range(w.side**2)]
    arcs = [[] for _ in range(n)]
    rev = [[] for _ in range(n)]
    for x,c in enumerate(w.cloud):
        if c<0:
            assert any(w.cloud[y]>=0 for y in adj[1][x])
            assert any(w.cloud[y]>=0 for y in adj[1][mate[x]])
            continue
        V[c].append(x)
        for y in adj[0][x]+adj[1][x]:
            if w.cloud[y]==c:
                arcs[x].append(mate[y])
                rev[mate[y]].append(x)
    for group in V:
        assert 72<=len(group)<=84
        for D in (arcs,rev):
            S = {group[0]}
            q = [group[0]]
            for x in q:
                for y in D[x]:
                    if y not in S:
                        S.add(y)
                        q.append(y)
            assert len(S)==len(group),(w.side,group[0],set(group)-S)
        count['strong clouds'] += 1
    count['graphs'] += 1


def main(full):
    count = Counter()
    # Tiny input rings for total edge-coverage tests, including both parities.
    for k in (4,8,12,16,20):
        for z in (0,1):
            a,b = 2*z,2*(z+2)
            r = HalfRing(0,(),0,k,((a,b),(a+1,b+1)),1,(),(),((0,1),))
            verify(r,None,count,True)
    verify(core(2,[(0,1,0)],0),(0,),count,full)
    verify(core(2,[(0,1,1)],1),(0,),count,False)
    verify(core(4,[(0,2,1),(0,1,0),(2,3,1)],1),(1,2),count,False)
    print(dict(count))


if __name__=='__main__':
    main('--full' in sys.argv)
