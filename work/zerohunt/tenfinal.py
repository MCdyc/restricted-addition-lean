"""Split h=4, indegree(4)=3 by indegree(0), then identify the remaining incoming pair."""
from ten import *
def profile(case):
    f=model(4,1)
    E=f.edges
    V=range(10);R=range(4);L=range(4,10)
    H={(i,j):(max(E.values())+1+4*(i-4)+j if i>=4 and j<4 else -1) for i in V for j in V}
    # Both first sources have no overflow, and 0 has at least one hidden label.
    base=f.unary(E[x,0] for x in L)
    f.add(-base[2])
    f.add(-base[1] if case==0 else base[1])
    if case:
        for x in R:f.add(-E[x,4] if x==case else E[x,4])
    # At most one row exceeds the four mandatory units of cost.
    extra=[]
    for y in V:
        d=f.unary(E[x,y] for x in V)
        if y in R:
            u=f.unary(H[x,y] for x in L)
            f.add(-u[2])
            extra.append(f.either(-d[1],u[1]))
        else:extra.append(-d[2])
    for a,b in combinations(extra,2):f.add(-a,-b)
    # First exceptional source has no earlier exceptional parent.
    for x in L:
        f.add(-H[x,0],*(f.both(E[x,p],E[p,0]) for p in L if x<p))
    # Every overfull row has a hidden pair among its direct parents.
    for y in V:
        w=f.unary([E[x,y] for x in V]+[H[x,y] for x in V],4)
        if len(w)==4:
            f.add(-w[3],*(f.both(H[x,r],f.both(E[x,y],E[r,y])) for r in R for x in L))
    return f
def search(case,seconds,solver):
    start=monotonic();f=profile(case)
    with Solver(name=solver,bootstrap_with=f.cnf) as s:
        ok=None;last=0
        while monotonic()-start<seconds:
            s.conf_budget(50000)
            ok=s.solve_limited()
            duration=monotonic()-start
            if ok is not None:break
            if duration-last>=25:
                print('progress',4,case,s.accum_stats()['conflicts'],round(duration,2),flush=True)
                last=duration
            if Path('haltfinal').exists():break
        if ok:replay(10,4,f.decode(s.get_model()))
        print(10,4,case,'open' if ok is None else 'unsat',f.nv,len(f.cnf),s.accum_stats()['conflicts'],round(monotonic()-start,2),flush=True)
if __name__=='__main__':
    jobs=[(int(k),int(sys.argv[1]),sys.argv[2]) for k in sys.argv[3:]]
    with Pool(min(4,len(jobs))) as p:p.starmap(search,jobs)

