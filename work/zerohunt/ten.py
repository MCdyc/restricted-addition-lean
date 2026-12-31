"""Solve the remaining 0->4 branches from extend.py by first ordinary indegree."""
from extend import *
from time import monotonic
from multiprocessing import Pool
def model(h,mode):
    f=Formula()
    f.model(10,h,1)
    E,H=enrich(f,10,h)
    f.add(E[0,4])
    V=range(10);R=range(4);L=range(4,10)
    incoming={i:f.unary(E[x,i] for x in V) for i in V}
    # Every overfull row has direct parents of both types. Both sources are not overfull.
    for y in V:
        lows=f.unary([E[x,y] for x in V]+[H[x,y] for x in V],h)
        if len(lows)<h:continue
        low=-lows[h-1]
        for g in R,L:
            f.add(low,*(E[x,y] for x in g))
    # Every exceptional row needs one hidden label, so restrict small and missing labels.
    f.atmost(list(H.values()),h*(h-1)//2-1)
    if h==4:
        for i in L:f.add(incoming[i][1])
        for i in R:f.add(incoming[i][0])
        f.atmost([-incoming[i][2] for i in L]+[-incoming[i][1] for i in R],1)
    f.add(incoming[4][h-2] if mode else -incoming[4][h-2])
    # Distinguish ties of *exceptional* sources by full outdegree (highest first).
    out={i:f.unary(E[i,x] for x in V) for i in R}
    for i,j in combinations(R,2):
        cond=[E[k,j] for k in range(i,j)]
        for u,v in zip(incoming[i],incoming[j]):cond.append(f.both(-u,v))
        for u,v in zip(out[i],out[j]):
            f.add(*cond,u,-v)
    return f
def run(h,mode,budget,solver='cadical195'):
    start=monotonic()
    f=model(h,mode)
    with Solver(name=solver,bootstrap_with=f.cnf) as s:
        ok=None
        last=0
        while monotonic()-start<budget:
            s.conf_budget(45000)
            ok=s.solve_limited()
            duration=monotonic()-start
            if ok is not None:break
            if duration-last>=25:
                print('progress',h,mode,s.accum_stats()['conflicts'],round(duration,2),flush=True)
                last=duration
            if Path('stop10').exists():break
        if ok:replay(10,h,f.decode(s.get_model()))
        print(10,h,mode,'open' if ok is None else 'unsat',f.nv,len(f.cnf),s.accum_stats()['conflicts'],round(monotonic()-start,2),flush=True)
if __name__=='__main__':
    jobs=[(int(x[0]),int(x[1]),int(sys.argv[1]),sys.argv[2]) for x in sys.argv[3:]]
    with Pool(min(4,len(jobs))) as p:p.starmap(run,jobs)

