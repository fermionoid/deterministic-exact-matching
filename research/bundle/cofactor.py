"""Evaluate one modular Pfaffian and all its one-edge derivatives, even at a singular point.

All input arithmetic uses a supplied odd prime field. See order-trap.md.
"""
from response import _interpolation
from palette import _input, _weights


def all_cofactors(a,p):
    """Return Pf(A), the skew matrix of upper-triangle partials and rank.

    The argument is consumed. The reverse pass uses no division by Pf(A).
    """
    n=len(a)
    if n%2:
        raise ValueError('expected even order')
    history=[]
    live=list(range(n))
    sign=1
    while live:
        pivot=next(((r,s) for r,i in enumerate(live)
                    for s in range(r+1,len(live)) if a[i][live[s]]%p),None)
        if pivot is None:
            break
        r,s=pivot
        if (r+s-1)%2:
            sign=-sign
        j=live.pop(s)
        i=live.pop(r)
        d=a[i][j]%p
        inv=pow(d,-1,p)
        # Keep pivot rows intact. They will be needed by the reverse pass.
        support=[u for u in live if a[i][u] or a[j][u]]
        history.append((i,j,d,inv,support))
        for k,u in enumerate(support):
            b=a[i][u]*inv%p
            c=a[j][u]*inv%p
            for v in support[k+1:]:
                z=(a[u][v]+c*a[i][v]-b*a[j][v])%p
                a[u][v]=z
                a[v][u]=(-z)%p
    rank=n-len(live)
    g=[[0]*n for _ in range(n)]
    if len(live)>=4:
        return 0,g,rank
    if live:
        u,v=live
        g[u][v],g[v][u]=1,p-1
        value=0
    else:
        value=1
    while history:
        i,j,d,inv,support=history.pop()
        # v^T G and -u^T G, with G still unscaled.
        b,c=g[i],g[j]
        for u in support:
            x,y=a[j][u],a[i][u]
            row=g[u]
            if x:
                for k in live:
                    b[k]+=x*row[k]
            if y:
                for k in live:
                    c[k]-=y*row[k]
        val=(value-inv*sum(b[u]*a[i][u] for u in support))%p
        g[i][j],g[j][i]=val,(-val)%p
        for pos,u in enumerate(live):
            b[u]%=p
            c[u]%=p
            g[u][i],g[u][j]=(-b[u])%p,(-c[u])%p
            for v in live[pos+1:]:
                z=g[u][v]*d%p
                g[u][v],g[v][u]=z,(-z)%p
        live.extend((i,j))
        value=value*d%p
    if sign<0:
        g=[[(-x)%p for x in row] for row in g]
    return (sign*value)%p,g,rank


def evaluate(n,edges,weights,p,degree=None):
    """Return all red coefficients and their partial derivatives.

    A smaller degree argument requires a proven upper bound on the red
    counts of all matchings, including those whose current weight is zero.
    """
    es=_input(n,edges)
    w=_weights(es,weights)
    if n%2:
        raise ValueError('expected even order')
    h=n//2
    degree=h if degree is None else degree
    if not 0<=degree<=h or p<=degree or p<=2:
        raise ValueError('check field and interpolation bound')
    values=[]
    ranks=[]
    shifts=[]
    for y in range(degree+1):
        mat=[[0]*n for _ in range(n)]
        for (i,j,red),x in zip(es,w):
            z=(mat[i][j]+(y*x if red else x))%p
            mat[i][j],mat[j][i]=z,(-z)%p
        value,g,rank=all_cofactors(mat,p)
        values.append(value)
        ranks.append(rank)
        shifts.append([g[i][j]*y%p if red else g[i][j] for i,j,red in es])
    out=[]
    for r,lag in enumerate(_interpolation(degree,p)):
        val=sum(c*x for c,x in zip(lag,values))%p
        grads=[0]*len(es)
        for c,row in zip(lag,shifts):
            if c:
                for i,x in enumerate(row):
                    grads[i]+=c*x
        out.append((val,[x%p for x in grads]))
    return out,ranks


def rescue(n,edges,weights,r,p):
    """Try the centre, then one unit change. No negative answer is issued."""
    out,ranks=evaluate(n,edges,weights,p)
    if not 0<=r<len(out):
        raise ValueError('target out of range')
    value,row=out[r]
    if value:
        return dict(answer='yes',residue=value,edge=None)
    i=next((e for e,x in enumerate(row) if x),None)
    if i is None:
        return dict(answer='unknown')
    return dict(answer='yes',residue=row[i],edge=i)
