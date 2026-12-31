"""Cross-check the ordinary PM cost distribution by sweeping the actual edges.
No use of the lift routines, the square-path parity proof, or an LP solver.
"""
from collections import Counter, defaultdict
from ultra_check_06_projection import Instance


def distribution(g):
    # Sweep in vertex order. A state lists later vertices already matched to the past.
    after=[[] for _ in range(g.n)]
    for edge,(a,b) in enumerate(g.edges):
        assert a<b
        after[a].append((b,g.p[edge]))
    data={0: Counter({0:1})}
    for i in range(g.n):
        update=defaultdict(Counter)
        for state,counts in data.items():
            if state&(1<<i):
                update[state^(1<<i)].update(counts)
            else:
                for v,c in after[i]:
                    if state&(1<<v):
                        continue
                    target=update[state|(1<<v)]
                    for value,mult in counts.items():
                        target[value+c]+=mult
        data=update
    assert set(data)=={0}
    return data[0]


if __name__=='__main__':
    for k in [7,30,34,38]:
        g=Instance(k,k!=7)
        cnt=distribution(g)
        best=min((w for w in cnt if w%2),default=None)
        print('vertices',g.n,'total',sum(cnt.values()),'min odd',best,
              'count at min odd',cnt.get(best,0),'low costs',sorted(cnt.items())[:10])
        assert cnt[0]==1
        if k==7:
            assert cnt==Counter({0:1,14:64})
        else:
            assert best==k//2 and cnt[best]==1
