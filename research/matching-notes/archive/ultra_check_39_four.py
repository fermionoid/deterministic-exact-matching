"""Finite state test for two virtual chords, all lengths. C=number of available groups."""
def add(W,c,s,front=False):
    a=W[c]
    t=(s,s)
    if a:
        if a[int(not front)]==s:return None
        t=(s,a[1]) if front else (a[0],s)
    return W[:c]+(t,)+W[c+1:]
def change(W,data,front=False):
    for c,s in data:
        W=add(W,c,s,front)
        if W is None:return None
    return W
def test(C):
    initial=set()
    for h in range(C):
        W=change((None,)*C,[(0,-1),(h,1),(1,-1)])
        if W is not None:initial.add((h,W))
    def step(U,char):
        nxt=set()
        for h,W in U:
            for c in range(C):
                if char=='L':Q=change(W,[(c,1),(h,-1)],True)
                if char=='R':Q=change(W,[(c,1),(h,-1)])
                if char=='M':
                    Q=tuple((-a[0],-a[1]) if a else None for a in W)
                    Q=change(Q,[(c,-1)])
                    if Q is not None:Q=change(Q,[(c,-1)],True)
                if Q is not None:nxt.add((h if char=='M' else c,Q))
        return frozenset(nxt)
    def output(U):
        ok=set()
        for h,W in U:
            for i in (0,1):
                T=change(W,[(i,1),(h,-1),(1-i,1)])
                if T is not None and all(not a or a[0]!=a[1] for a in T):ok.add(i)
        return sorted(ok)
    from collections import deque
    queue=deque([('',frozenset(initial))])
    seen={};bad=[]
    while queue:
        w,U=queue.popleft()
        if U in seen:continue
        seen[U]=w
        if len(output(U))<2:bad.append((w,len(U),output(U)))
        for char in 'LMR':queue.append((w+char,step(U,char)))
        if len(seen)>100000:break
    other=[(w,ch,seen[step(U,ch)]) for U,w in seen.items() for ch in 'LMR'
            if len(output(step(U,ch)))<2 and len(w)>0]
    assert C==3 and len(seen)==34 and bad==[('M',4,[0])] and not other
    def display(U):
        def symbol(a):
            if not a:return '.'
            return {(-1,-1):'n',(1,1):'p',(-1,1):'u',(1,-1):'d'}[a]
        return ' '.join(str(h)+''.join(symbol(a) for a in W) for h,W in sorted(U,key=str))
    print('reached',len(seen))
    for U,w in seen.items():
        print(w or '-',*(seen[step(U,ch)] or '-' for ch in 'LMR'),''.join(map(str,output(U))),display(U))
    print(C,len(seen),max(map(len,seen.values())),len(bad),bad[:10],len(other),other[:10],flush=True)
if __name__=='__main__':
    test(3)
