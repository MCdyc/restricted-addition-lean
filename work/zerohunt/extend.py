from check import *
from pathlib import Path
def enrich(f,n,h):
    V=range(n);R=range(4);L=range(4,n)
    E=f.edges
    # variable order in check.Formula.model
    H={(i,j):(max(E.values())+1+4*(i-4)+j if i>=4 and j<4 else -1) for i in V for j in V}
    F={(x,y):f.both(E[x,y],-H[y,x]) for x in V for y in V}
    f.atmost([E[x,y] for x in R for y in R],4)
    # Every cut has at least one forward edge out.
    for m in range(1,(1<<n)-1):
        f.add(*(F[x,y] for x in V if m>>x&1 for y in V if not m>>y&1))
    # For equal indegrees choose lexicographically largest vector of incident
    # exceptions among ordinary sources.
    incoming={i:f.unary(E[x,i] for x in V) for i in V}
    for i,j in combinations(L,2):
        cond=[E[k,j] for k in range(i,j)]
        for u,v in zip(incoming[i],incoming[j]):
            cond.append(f.both(-u,v))
        for u,v in [(E[r,i],E[r,j]) for r in R]+[(E[i,r],E[j,r]) for r in R]:
            f.add(*cond,u,-v)
            cond.append(f.both(u,-v))
    # Direct consequences of missing labels around induced directed cycles.
    for b in V:
        for a in V:
            if E[a,b]==-1:continue
            for c in V:
                if E[b,c]==-1 or c==a:continue
                f.add(-E[a,b],-E[b,c],E[a,c],H[a,c],-f.order[(a,b),(b,c)])
    # Any directed cycle contains a turn with its source reaching its target.
    # For a chordless cycle this pair must be hidden.
    return E,H
def branch(h,mode,seconds):
    from time import monotonic
    start=monotonic()
    f=Formula();f.model(10,h,1);E,H=enrich(f,10,h)
    # First ordinary row cannot send to any ordinary predecessor.
    # Branch by whether it is reached from the first exceptional vertex.
    f.add(E[0,4] if mode else -E[0,4])
    with Solver(name="cadical195",bootstrap_with=f.cnf) as s:
        ok=None
        while monotonic()-start<seconds:
            s.conf_budget(55000)
            ok=s.solve_limited()
            if ok is not None:break
        if ok:replay(10,h,f.decode(s.get_model()))
        print(10,h,mode,'open' if ok is None else 'unsat',f.nv,len(f.cnf),s.accum_stats()['conflicts'],round(monotonic()-start,2),flush=True)
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(4) as p:p.starmap(branch,[(h,m,int(sys.argv[1])) for h in (4,5) for m in (0,1)])

