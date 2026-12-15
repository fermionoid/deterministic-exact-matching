"""Exhaust canonical complete-pair contact models. Every pair of requests
shares exactly one matching edge, no triple contacts. No hidden solver."""
from itertools import combinations, permutations, product
from ultra_check_91_switches import graph,matcher
from collections import defaultdict

def canonical(rows,subset):
    reduced=[]
    for i in subset:
        used=[(j,s) for j,s in rows[i] if j in subset]
        reduced.append((i,used))
    order=[subset[0]]+[j for j,s in reduced[0][1]]
    pos={i:k for k,i in enumerate(order)}
    outputs={}
    for i,used in reduced:
        out=[(pos[j],s) for j,s in used]
        if out[0][0]>out[-1][0]:
            out=[(j,s^1) for j,s in out[::-1]]
        outputs[pos[i]]=out
    keys={e:t for t,e in enumerate(combinations(range(len(subset)),2))}
    return tuple(tuple(2*keys[tuple(sorted((i,j)))]+(0 if i<j else s^dict(outputs[j])[i])
                       for j,s in outputs[i]) for i in range(len(subset)))


def allrows(n):
    choices=[[(tuple(range(1,n)))]]+[
        [q for q in permutations(j for j in range(n) if i!=j) if q[0]<q[-1]]
        for i in range(1,n)]
    for order in product(*choices):
        yield order


def signed(order,sign):
    n=len(order)
    keys={e:t for t,e in enumerate(combinations(range(n),2))}
    return [[(j,0 if i<j else sign>>keys[j,i]&1) for j in row] for i,row in enumerate(order)]


def fail(routes,k):
    n=len(routes)
    D,rr=graph(routes,n*(n-1)//2)
    can=matcher(D)
    return not any(can(qq) for qq in combinations(rr,k))

if __name__=="__main__":
    keep=set()
    check=0
    for order in allrows(4):
        for sig in range(64):
            key=canonical(signed(order,sig),range(4))
            check+=1
            if fail(key,2):
                keep.add(key)
    print("n4 tested",check,"no pair",len(keep))
    print("n4 no pair canonical patterns",sorted(keep)[:5])
    # For five rows first require the induced submodel on 0..3 be one of
    # the good four-row patterns. The order on row 0 is fixed increasing.
    quads=list(combinations(range(5),4))
    candidates=0
    survivors=0
    successes=[]
    for base in keep:
        pairlist=list(combinations(range(4),2))
        first=[[(sum(pairlist[x//2])-i,x%2) for x in r] for i,r in enumerate(base)]
        for slots in product(range(4),repeat=3):
            for tail in permutations(range(4)):
                if tail[0]>tail[-1]:
                    continue
                for signs in product((0,1),repeat=4):
                    rows=[list(a) for a in first]+[[(j,signs[j]) for j in tail]]
                    for i,pos in enumerate((3,)+slots):
                        rows[i].insert(pos,(4,0))
                    candidates+=1
                    if not all(canonical(rows,q) in keep for q in quads[1:]):
                        continue
                    survivors+=1
                    key=canonical(rows,range(5))
                    if fail(key,2):
                        successes.append(key)
    print("n5 extend candidates",candidates,"survive all n4 constraints",survivors,
          "no pair",len(successes))
    if successes:
        print(successes[0])


    keep5=set(successes)
    print("n5 canonical distinct, no pair nor triple",len(keep5),sum(fail(rows,3) for rows in keep5))
    # Join two good five-row submodels over the common four rows.
    def decode5(base):
        pairlist=list(combinations(range(5),2))
        rows=[[(sum(pairlist[x//2])-i,x%2) for x in r] for i,r in enumerate(base)]
        for i in range(1,4):
            old=[v for v,s in rows[i] if v!=4]
            if old[0]>old[-1]:
                rows[i]=[(v,s^1) for v,s in rows[i][::-1]]
        # Put each contact bit on its higher-numbered row.
        return [[(j,0 if i<j else s^dict(rows[j])[i]) for j,s in r] for i,r in enumerate(rows)]
    assert len(keep5)==126 and len(keep)==129
    groups=defaultdict(list)
    for base in keep5:
        row=decode5(base)
        groups[canonical(row,range(4))].append(row)
    def merges(ra,rb,i):
        out=[]
        old=[(v,s) for v,s in ra if v<4]
        assert old==[(v,s) for v,s in rb if v<4]
        a=ra.index((4,0))
        b=rb.index((4,0))
        for alt in range(1+int(a==b and i>0)):
            pieces=[(2*j+1,v) for j,v in enumerate(old)]+[(2*a,(4+alt,0)),(2*b,(5-alt,0))]
            out.append([v for _,v in sorted(pieces,key=lambda q:q[0])])
        return out
    checked=survive=ok=0
    for group in groups.values():
        for a,b in product(group,repeat=2):
            for top in product(*(merges(a[i],b[i],i) for i in range(4))):
                for apos,bpos,sign in product(range(5),range(5),range(2)):
                    ll=a[4].copy()
                    rr=b[4].copy()
                    ll.insert(apos,(5,0))
                    rr.insert(bpos,(4,sign))
                    rows=list(top)+[ll,rr]
                    checked+=1
                    if all(canonical(rows,q) in keep5 for q in list(combinations(range(6),5))[2:]):
                        survive+=1
                        if survive==1:
                            print("passes induced constraints",canonical(rows,range(6)))
                        if fail(canonical(rows,range(6)),2):
                            ok+=1
                            if ok==1:
                                print("n6 winner",canonical(rows,range(6)))
    print("n6 join trials, survive, no pair",checked,survive,ok)
    assert (checked,survive,ok)==(69600,1,0)
