"""Smoke tests for the arithmetic encoding and the completeness of local logs."""
import sys
from pathlib import Path
from itertools import product
from check import Formula, Solver

def truth(v, positive):
    return (abs(v) in positive) == (v>0)

def arithmetic():
    # Include common subexpressions, positive and negative constants, complements
    # and multiple occurrences, as in unary counts of threshold Booleans.
    f=Formula()
    a,b,c,d,e,x=[f.var() for _ in range(6)]
    xs=[a,-b,c,1,-1,d,d,-d,e,x]
    ys=[b,-e,x,1,b,-a]
    left=f.unary(xs)
    right=f.unary(ys)
    small=f.unary(xs,3)
    with Solver(name="cadical195",bootstrap_with=f.cnf) as solver:
        for signs in product((-1,1),repeat=6):
            lits=[v*s for v,s in zip((a,b,c,d,e,x),signs)]
            assert solver.solve(assumptions=lits)
            positive=set(solver.get_model())
            for vec,t in [(xs,left),(ys,right),(xs,small)]:
                z=sum(truth(v,positive) for v in vec)
                for i,v in enumerate(t):
                    assert truth(v,positive)==(i<z)
    f.more(xs,ys)
    f.atmost(xs,7)
    with Solver(name="cadical195",bootstrap_with=f.cnf) as solver:
        for signs in product((-1,1),repeat=6):
            lits=[v*s for v,s in zip((a,b,c,d,e,x),signs)]
            positive=set(lits+[1])
            s=sum(truth(v,positive) for v in xs)
            t=sum(truth(v,positive) for v in ys)
            assert solver.solve(assumptions=lits)==(t<s<=7)
    print('arithmetic: 64 assignments, unary and inequality checks passed')

def cyclic_example():
    # Previously obtained legal equality witness. Relax only numerical bounds
    # and check all edge, temporal, label and topological symmetry constraints.
    class Structural(Formula):
        def more(self,*_):pass
        def atmost(self,*_):pass
    raw = """7>2 4>7 6>7 4>6 8>6 5>6 3>4 3>9 3>7 1>4
             5>3 1>3 0>6 8>4 0>4 9>1 0>9 5>9 8>3 0>3
             0>5 2>5 0>2 8>2 8>5 8>9 8>0 1>0 8>7 1>8"""
    es = [tuple(map(int,e.split('>'))) for e in raw.split()]
    parents=[set() for _ in range(10)]
    labels=[{x} for x in range(10)]
    for x,y in es:
        parents[y].add(x)
        labels[y]|=labels[x]
    R={i for i in range(10) if labels[i]-parents[i]-{i}}
    assert len(R)==4
    assert all(not ((labels[i]-parents[i]-{i}) & R) for i in R)
    assert len(es)==30 and max(map(len,labels))==5
    mapping=[]
    for available in [R.copy(),set(range(10))-R]:
        while available:
            chosen=min((i for i in available if not parents[i]&available),key=lambda i:(len(parents[i]),i))
            mapping.append(chosen)
            available.remove(chosen)
    es=[(mapping.index(x),mapping.index(y)) for x,y in es]
    f=Structural()
    f.model(10,5,False)
    assumptions=[v if e in es else -v for e,v in f.edges.items()]
    assumptions += [f.order[e,g] for e,g in zip(es,es[1:])]
    with Solver(name='cadical195',bootstrap_with=f.cnf) as solver:
        assert solver.solve(assumptions=assumptions)
        assert f.decode(solver.get_model())==es
    print("structural clauses accept the ten-point equality example with a forced contact cycle")

def audit():
    seen={}
    for log in ('d3.log','d4.log'):
        for z in Path(log).read_text(encoding='utf-8-sig').splitlines():
            n,h,ans,vars,clauses,conflicts,_=z.split()
            n,h=int(n),int(h)
            assert ans=='unsat' and (n,h) not in seen
            assert n-h!=4 or int(conflicts)<350000
            seen[n,h]=log
            if '--rebuild' in sys.argv:
                f=Formula()
                f.model(n,h,1 if (n,h)==(9,4) else 2)
                assert (f.nv,len(f.cnf))==(int(vars),int(clauses))
                del f
    want={(n,n-d) for d in [3,4] for n in range(d+4,4*d+3)}|{(9,4)}
    assert set(seen)==want
    print('logs: all',len(want),'required parameter pairs present and reported unsat')
    if '--rebuild' in sys.argv:print('formula sizes and variable counts match all reported runs')
    print('This script does not verify proofs of unsatisfiability.')

if __name__=='__main__':
    arithmetic()
    cyclic_example()
    audit()

