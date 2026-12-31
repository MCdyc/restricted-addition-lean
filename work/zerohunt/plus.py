from extend import *
def extra(f,E,H,n,h):
    V=range(n);R=range(4);L=range(4,n)
    # Every overfull row has a hidden pair among its direct parents.
    low={}
    for y in V:
        w=f.unary([E[x,y] for x in V]+[H[x,y] for x in V],h)
        low[y]=-w[h-1] if len(w)==h else 1
        f.add(low[y],*(f.both(H[x,r],f.both(E[x,y],E[r,y])) for r in R for x in L))
    # Strict cut crossing for suffixes, where both parts have no backwards edges.
    for a in range(5):
        for b in range(4,n+1):
            if (a,b) in ((0,4),(4,n)):continue
            f.more([E[x,y] for x in range(a,4) for y in range(4,b)]+
                   [E[x,y] for x in range(b,n) for y in range(a)],
                   [H[x,y] for x in range(4,b) for y in range(a,4)])
    # Upper bound on number of small rows from total cost and four hidden labels.
    small=[]
    for y in V:
        w=f.unary([E[x,y] for x in V]+[H[x,y] for x in V],h-1)
        small.append(-w[h-2] if len(w)==h-1 else 1)
    f.atmost(small,h*(h-1)//2-5)
def run(h,mode,seconds):
    from time import monotonic
    start=monotonic();n=10
    f=Formula();f.model(n,h,1);E,H=enrich(f,n,h);extra(f,E,H,n,h)
    f.add(E[0,4] if mode else -E[0,4])
    with Solver(name="cadical195",bootstrap_with=f.cnf) as s:
        ok=None
        while monotonic()-start<seconds:
            s.conf_budget(30000)
            ok=s.solve_limited()
            if ok is not None:break
        if ok:replay(10,h,f.decode(s.get_model()))
        print(10,h,mode,'open' if ok is None else 'unsat',f.nv,len(f.cnf),s.accum_stats()['conflicts'],round(monotonic()-start,2),flush=True)
if __name__=='__main__':
    run(*map(int,sys.argv[1:]))

