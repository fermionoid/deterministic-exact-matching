"""Polynomial time high-rank witness. See dyadic_witness.md. Python 3.10+."""
from dyadic_joins import bits, graph_space, compact_graph


def mul(a, b):
    """Carry-free polynomial product over F_2."""
    if a.bit_count() > b.bit_count():
        a, b = b, a
    u=0
    for j in bits(a):
        u ^= b << j
    return u


def exact_div(num, den):
    assert den
    if den==1:
        return num
    ans=0
    while num:
        k=num.bit_length()-den.bit_length()
        if k<0:
            raise ArithmeticError("non-exact division")
        num ^= den<<k
        ans ^= 1<<k
    return ans


def det(A):
    """Fraction-free elimination of a binary polynomial matrix, in place."""
    n=len(A)
    if not n:
        return 1
    den=1
    for i in range(n-1):
        p=next((h for h in range(i,n) if A[h][i]),None)
        if p is None:
            return 0
        A[p],A[i]=A[i],A[p]
        for h in range(i+1,n):
            for j in range(i+1,n):
                A[h][j]=exact_div(mul(A[h][j],A[i][i]) ^
                                  mul(A[h][i],A[i][j]),den)
        den=A[i][i]
    return A[-1][-1]


def parity_count(n, edges, target, rem, q):
    """Parity of the number of T-joins at the specified residue.

    Work and storage depend on the *numerical* modulus, not its bit length.
    For large binary moduli use solve() and its rank check.
    """
    if q <= 0:
        raise ValueError("positive modulus required")
    compact=compact_graph(n,edges,target)
    if compact is None:
        return 0
    n,edges,target=compact
    if target.bit_count() & 1:
        return 0
    ports=[[] for _ in range(n)]
    p=2*len(edges)
    for i,(u,v,w) in enumerate(edges):
        ports[u].append(2*i)
        ports[v].append(2*i+1)
    for v,cl in enumerate(ports):
        if (len(cl) ^ (target>>v)) & 1:
            cl.append(p)
            p+=1
    A=[[0]*p for _ in range(p)]
    for cl in ports:
        for s in cl:
            for t in cl:
                if t!=s:
                    A[s][t]=1
    for i,(u,v,w) in enumerate(edges):
        A[2*i][2*i+1] ^= 1<<(w%q)
        A[2*i+1][2*i] ^= 1<<(w%q)
    return sum(j%(2*q)==2*(rem%q) for j in bits(det(A)))%2


def tree_coords(n, edges):
    """Return (chord index, fundamental cycle vector) pairs."""
    rows=[0]*n
    for i,(u,v,w) in enumerate(edges):
        rows[u]^=1<<i
        rows[v]^=1<<i
    piv={}
    for a in rows:
        while a:
            p=a.bit_length()-1
            if p not in piv:
                piv[p]=a
                break
            a^=piv[p]
    out=[]
    for i in range(len(edges)):
        if i in piv:
            continue
        v=1<<i
        for p in sorted(piv):
            if (piv[p]&v).bit_count()&1:
                v|=1<<p
        out.append((i,v))
    return out


def principal_indices(pairs, odd, count):
    """Congruence by pivoting outside selected axes. Return None on low rank."""
    axes=list(pairs)
    chosen=[]
    while len(chosen)<count:
        pivot=next(((i,j) for i,(_,a) in enumerate(axes)
                    for j,(_,b) in enumerate(axes[:i]) if (a & b & odd).bit_count()&1),None)
        if pivot is None:
            return None
        i,j=pivot
        left,a=axes.pop(i)
        right,b=axes.pop(j)
        chosen.extend((left,right))
        for h,(label,x) in enumerate(axes):
            axes[h]=(label,x ^ (b if (x&odd&a).bit_count()&1 else 0)
                            ^ (a if (x&odd&b).bit_count()&1 else 0))
    return chosen


def high_graph(n, edges, target, rem, q):
    """An odd residual family as a mask of allowed physical edges.

    Returns None in the low-rank case, and
    raises ValueError for impossible linear or parity constraints.
    """
    if q<4 or q & (q-1):
        raise ValueError("expected a power of two >= 4")
    compact=compact_graph(n,edges,target)
    if compact is None:
        raise ValueError("inconsistent target")
    n,edges,target=compact
    affine=graph_space(n, [(u,v) for u,v,w in edges], target)
    if affine is None:
        raise ValueError("inconsistent target")
    pairs=tree_coords(n,edges)
    odd=sum(1<<i for i,(_,_,w) in enumerate(edges) if w&1)
    j,b=next(((i,a) for i,a in pairs if (a&odd).bit_count()&1),(None,0))
    if b==0 and ((affine[0]&odd).bit_count() ^ rem)&1:
        raise ValueError("inconsistent parity")
    frame=[(i,a^(b if (a&odd).bit_count()&1 else 0)) for i,a in pairs if i!=j]
    chosen=principal_indices(frame,odd,q-2)
    if chosen is None:
        return None
    allowed=(1<<len(edges))-1
    for i,a in pairs:
        if i!=j and i not in chosen:
            allowed ^= 1<<i
    return allowed


def high_witness(n, edges, target, rem, q):
    """None means the hypotheses are not met. Inconsistent targets raise."""
    compact=compact_graph(n,edges,target)
    if compact is None:
        raise ValueError("inconsistent target")
    n,edges,target=compact
    allowed=high_graph(n,edges,target,rem,q)
    if allowed is None:
        return None
    ids=list(bits(allowed))
    pool=[edges[i] for i in ids]
    if not parity_count(n,pool,target,rem,q):
        raise ArithmeticError("expected odd residual count")
    result=0
    while pool:
        i=ids.pop()
        u,v,w=pool.pop()
        if not parity_count(n,pool,target,rem,q):
            result |= 1<<i
            target ^= (1<<u)^(1<<v)
            rem-=w
    if target or rem%q:
        raise ArithmeticError("invalid recovered witness")
    return result
