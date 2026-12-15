"""Stream a genuine single-circle c=4 obstruction, without quadratic snapshots."""
import four_defects as main

def test():
    s='+'*14
    for r,n in [(1,3),(8,31),(15,451),(25,10083)]:
        s=r*s+'-'*n
    s+='-'*17
    assert len(s)==84000 and s.count('-')==42000
    pairs,X,Y=main.word(s)
    assert len(pairs)==183000 and len(X)==len(Y)==48000
    n=2*len(pairs)
    p=[None]*n
    for i,j in pairs:
        assert p[i]==p[j]==None and abs(i-j)>=2
        p[i]=j
        p[j]=i
    assert None not in p
    def coverage(M):
        z=bytearray(n)
        for i,j in M:
            assert j==i+1 and not z[i] and not z[j]
            z[i]=z[j]=1
        assert all(z[i]==z[j] for i,j in pairs)
        return z
    start=coverage(X)
    end=coverage(Y)
    z=start[:]
    M=set(X)
    steps=defects=peak=back=0
    for H in main.route(pairs,X,Y):
        assert all((e in X)!=(e in Y) for e in H)
        old={v:z[v] for e in H for v in e}
        for i,j in M.intersection(H):
            assert z[i] and z[j]
            z[i]=z[j]=0
        for i,j in H-M:
            assert not z[i] and not z[j]
            z[i]=z[j]=1
        M.symmetric_difference_update(H)
        assert len(M)==len(X)
        changes={i for i,t in old.items() if t!=z[i]}
        assert 0<len(changes)<=4 and all(start[i]!=end[i] for i in changes)
        steps+=1
        back+=any(old[i]!=start[i] for i in changes)
        for i in changes:
            if p[i] not in changes:defects+=1 if z[i]!=z[p[i]] else -1
        assert 0<=defects<=4 and not (defects%2)
        peak=max(peak,defects)
    assert M==Y and z==end and defects==0 and back>0
    print('84000-single',len(pairs),len(X),steps,back,peak)

if __name__=='__main__':test()

