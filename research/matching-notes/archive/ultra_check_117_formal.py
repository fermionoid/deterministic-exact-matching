"""Exhaustive comparison on formal quotients, independent of step weights."""
from itertools import combinations, product
from collections import Counter
from ultra_check_117_cut import parts,nxt_vec,winners,acyclic
import first_gap as f

def signed_forms(n):
    for word in parts(n):
        first=tuple(word.index(i) for i in word)
        rest=[i for i in range(n) if first[i]!=i]
        for signs in product((0,1),repeat=len(rest)):
            orient=dict(zip(rest,signs))
            yield tuple(2*u+orient.get(i,0) for i,u in enumerate(first))

def sizes(n,m=1):
    if not n:
        yield ()
    for i in range(m,n+1):
        for suffix in sizes(n-i,i):
            yield (i,)+suffix

def generate(nxt,F):
    n=len(nxt)
    prev=[nxt.index(i) for i in range(n)]
    positions=set(range(n))
    def gen(done,last,sign,history):
        if len(done)==n:
            yield tuple(sign[i] for i in range(n)),history
            return
        ends={i for i in positions-done if i in F or prev[i] in F or nxt[i] in done or prev[i] in done}
        for blocks in f.block_shapes(ends,prev,nxt,F,done,last,n):
            now={p:2*B[0][0]+bit for B in blocks for p,bit in B}
            yield from gen(done|set(now),set(now),{**sign,**now},history+[set(now)])
    yield from gen(set(),set(),{},[])

def verify_rivals(nxt,F,form,history):
    n=len(nxt)
    bins=[2*sum(x<i for x in F)+(i in F) for i in range(n)]
    alt=frozenset({(0,2*n+3,frozenset())})
    done=set()
    for batch in history:
        now=batch|done
        newly_closed={i for i in now if nxt[i] in now and (i in batch or nxt[i] in batch)}
        boundary={s for i in now if nxt[i] not in now or nxt.index(i) not in now
                  for s in [form[i],form[i]^1]}
        alt=f.next_cuts(alt,newly_closed,form,nxt,F,bins,boundary,len(F))
        assert alt
        done=now
    return all(delta%2 for _,delta,_ in alt)

def run():
    stats=Counter()
    for n in range(1,6):
        forms=list(signed_forms(n))
        for lengths in sizes(n):
            nxt=nxt_vec(lengths)
            for d in range(1,n+1):
                for F in combinations(range(n),d):
                    truth={form for form in forms if acyclic(form,nxt,F)}
                    stats['tests']+=len(forms)
                    stats['formal cuts']+=1
                    got=set()
                    for form,history in generate(nxt,set(F)):
                        assert form not in got and form in truth,(nxt,F,form,history)
                        got.add(form)
                        correct=winners(form,nxt)[d-1]==F
                        assert verify_rivals(nxt,F,form,history)==correct
                        stats['acyclic']+=1
                        stats['winner']+=correct
                        stats['max rounds']=max(stats['max rounds'],len(history))
                    assert truth==got,(nxt,F,truth-got)
        print(n,dict(stats))

if __name__=='__main__':
    run()

