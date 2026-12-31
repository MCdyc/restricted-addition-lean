from ten import *
def sharp(f,h):
    n=10;V=range(n);R=range(4);L=range(4,n)
    E=f.edges
    H={(i,j):(max(E.values())+1+4*(i-4)+j if i>=4 and j<4 else -1) for i in V for j in V}
    # A high row has a hidden pair among its direct parents.
    low={}
    for y in V:
        w=f.unary([E[x,y] for x in V]+[H[x,y] for x in V],h)
        low[y]=-w[h-1] if len(w)==h else 1
        f.add(low[y],*(f.both(H[x,r],f.both(E[x,y],E[r,y])) for r in R for x in L))
    # In particular both first sources are low and determined by indegree/hidden.
    f.add(low[0]);f.add(low[4])
    # For the first exceptional vertex, no ordinary source of hidden information
    # can be among its parents. It needs a second ordinary row directly sending.
    for x in L:
        f.add(-H[x,0],*(f.both(E[x,p],E[p,0]) for p in L if x<p))
    # Every hidden pair needs an intermediate direct successor of the label,
    # allowed at destination, which knows how to reach that destination.
    for x in L:
        for r in R:
            f.add(-H[x,r],*(f.both(E[x,p],f.either(E[p,r],H[p,r])) for p in V if x!=p and p!=r))
    # Fixed timing of unused pairs. Lexicographically sorted after the used ones.
    pairs=list(combinations(V,2))
    used={p:f.either(E[p],E[p[::-1]]) for p in pairs}
    for a,b in combinations(pairs,2):
        f.add(-used[a],used[b],f.order[a,b])
        f.add(used[a],-used[b],-f.order[a,b])
        f.add(used[b],f.order[a,b])
def run2(h,branch,budget,solver='cadical195'):
    start=monotonic()
    f=model(h,1)
    sharp(f,h)
    if h==4:
        for a in range(1,4):
            if str(a) in branch:continue
            f.add(f.edges[a,4])
    if h==5:
        deg0=f.unary(f.edges[i,0] for i in range(4,10))
        for a in range(1,4):
            if str(a) in branch:continue
            f.add(-deg0[a-1],deg0[a])
    with Solver(name=solver,bootstrap_with=f.cnf) as s:
        ok=None;last=0
        while monotonic()-start<budget:
            s.conf_budget(40000)
            ok=s.solve_limited()
            duration=monotonic()-start
            if ok is not None:break
            if duration-last>=25:
                print('progress',h,branch,s.accum_stats()['conflicts'],round(duration,2),flush=True)
                last=duration
            if Path('haltsharp').exists():break
        if ok:replay(10,h,f.decode(s.get_model()))
        print(10,h,branch,'open' if ok is None else 'unsat',f.nv,len(f.cnf),s.accum_stats()['conflicts'],round(monotonic()-start,2),flush=True)
if __name__=='__main__':
    jobs=[(int(x[0]),x[1:],int(sys.argv[1]),sys.argv[2]) for x in sys.argv[3:]]
    with Pool(min(4,len(jobs))) as p:p.starmap(run2,jobs)

