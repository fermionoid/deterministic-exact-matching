"""Partition chords on a cyclic word into groups with alternating signs.
Input [(chord_id, +1/-1), ...], each id a nonnegative integer occurring twice.
Return list of groups (sets of ids), or None if infeasible.
"""
from collections import Counter

def check_group(word,group):
    z=[s for x,s in word if x in group]
    return bool(z) and all(a!=b for a,b in zip(z,z[1:]+z[:1]))

def check_word(word):
    if any(not isinstance(i,int) or i<0 or s not in (1,-1) for i,s in word):
        raise ValueError("use nonnegative integral names and signs +1,-1")
    if any(k!=2 for k in Counter(i for i,s in word).values()):
        raise ValueError("each id must occur exactly twice")

def tight(word):
    # Returns False if impossible, an interval if available, None if no such split.
    N=len(word)
    n=N//2
    split=None
    if sum(s for _,s in word)!=0:return False
    for i in range(N):
        crossed=set()
        diff=0
        for d in range(1,n+1):
            x,s=word[(i+d-1)%N]
            diff+=s
            crossed.symmetric_difference_update((x,))
            k=len(crossed)
            if abs(diff)>k:return False
            if split is None and abs(diff)==k and d>k and N-d>k:
                split=(i,d,1 if diff<=0 else -1)
    return split

def small(word):
    # Runs <= 4 implies every group has at most two chords.
    import networkx as nx
    ids=sorted(set(i for i,_ in word))
    n=len(ids)
    G=nx.Graph()
    G.add_nodes_from(range(2*n))
    for i,z in enumerate(ids):
        if check_group(word,{z}):G.add_edge(i,i+n)
        for j in range(i):
            if check_group(word,{z,ids[j]}):G.add_edge(i,j)
            G.add_edge(i+n,j+n)
    ans=nx.algorithms.matching.max_weight_matching(G,maxcardinality=True)
    assert len(ans)==n
    return [{ids[i] for i in a if i<n} for a in ans if min(a)<n]

def removable(word):
    sides={}
    for x,s in word:
        if x in sides and sides[x]!=s:return {x}
        sides[x]=s
    for x,a in sides.items():
        if a<0:continue
        for y,b in sides.items():
            if b<0 and check_group(word,{x,y}):return {x,y}
    raise AssertionError("missing crossing pair")

def glue(U,V,cross):
    A=[S for S in U+V if not S&cross]
    for groups in [U,V]:
        assert all(len(S&cross)<=1 for S in groups)
    u={x:S for S in U for x in S&cross}
    v={x:S for S in V for x in S&cross}
    return A+[u[x]|v[x] for x in sorted(cross)]

def partition_chords(word):
    word=list(word); check_word(word)
    if tight(word) is False:return None
    stack=[("solve",word)]
    out=[]
    while stack:
        op,t=stack.pop()
        if op=="append":
            out[-1].append(t);continue
        if op=="glue":
            V=out.pop();U=out.pop()
            out.append(glue(U,V,t));continue
        if not t:out.append([]);continue
        if sum(t[i][1]!=t[i-1][1] for i in range(len(t)))<=4:
            out.append(small(t));continue
        split=tight(t)
        if split is None:
            T=removable(t)
            stack.append(("append",T))
            stack.append(("solve",[(x,s) for x,s in t if x not in T]))
        else:
            assert split is not False
            i,d,a=split
            w=t[i:]+t[:i]
            L,R=w[:d],w[d:]
            H={i for i,s in L}&{i for i,s in R}
            stack.append(("glue",H))
            stack.append(("solve",R+[(x,-a) for x in sorted(H)]))
            stack.append(("solve",L+[(x,a) for x in sorted(H)]))
    assert len(out)==1
    groups=out[0]
    assert all(check_group(word,g) for g in groups)
    assert Counter(x for g in groups for x in g)==Counter(set(i for i,s in word))
    return groups
