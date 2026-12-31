from ultra_check_127_audit import Graph,short,Random,combinations
def run():
    rng=Random(127)
    for d in (8,12,16,20,24,28,32,36,40):
        n=0;yes=0
        for i in range(3000):
            ch=short(d,rng,rng.choice([1,.9,.7,.65]))
            G=Graph(d,d//2,ch)
            if G.search() is not None:continue
            n+=1
            Q=list(G.roots())
            for t in Q:
                if G.success(t):
                    yes+=1
                    print("FOUND",d,ch,len(Q),[bool(G.search(m)) for m in range(4)],flush=True)
                    if not any(G.search(m) for m in range(4)):
                        for k in range(len(ch)+1):
                            for C in combinations(ch,k):
                                H=Graph(d,d//2,C)
                                if H.search() is None and next(H.matchings(0,d//2),None):
                                    print("minimum among these subsets",d,C)
                                    return
                    break
                if len(Q)>150000:break
                Q.extend(G.rev(t,True))
        print("end",d,n,yes,flush=True)
if __name__=='__main__':run()

