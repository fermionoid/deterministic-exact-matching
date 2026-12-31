"""Verify fixed counterexamples by direct tuples, independent of bit packing."""
from ultra_check_252_trial import prepare,canonical,bfs,closure
from collections import Counter,deque


def l1(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))


def check(w,d,expected):
    data=prepare(w,d)
    edges,_,keys,groups=data
    assert len(groups[()])==1
    target=groups[()][0]
    initial=sum(canonical(w,d),[])[:d]
    c0=tuple(sum((w[i]==a)+(w[i+1]==a) for i in initial) for a in dict.fromkeys(w))
    ok,states=bfs(w,d,data)
    pending=deque([c0])
    seen={keys[c0]:c0}
    while pending:
        c=pending.popleft()
        for y in sorted(edges):
            if y==c or l1(c,y)>4:continue
            assert keys[y]
            if keys[y] not in seen:
                seen[keys[y]]=y
                pending.append(y)
    assert not ok and seen==states and len(seen)==expected
    assert set(seen)==set(groups)-{()}
    assert all(l1(c,target)>4 for c in seen.values())
    assert all(keys[y] in seen for c in seen.values() for y in edges if y!=c and l1(c,y)<=4)
    print(w,d,canonical(w,d),c0,target,edges[target],len(edges),len(seen),
          Counter(l1(c,target) for c in seen.values()))
    if d==3:
        for k,c in seen.items():print(''.join(k),''.join(map(str,c)),edges[c])
    physical=prepare(w,d,True)
    safe=closure(physical)
    print('physical maximal safe keys',len(safe),'actual physical BFS success',bfs(w,d,physical,physical=True)[0])


if __name__=='__main__':
    check('aabccdefebfd',3,24)
    check('abcdefgbdacfeg',4,54)

