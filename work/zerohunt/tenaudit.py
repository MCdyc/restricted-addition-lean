"""Rebuild the nine CNFs and test structural constraints on a tight integer example.
This is an encoding and log smoke test; it does not check UNSAT certificates.
"""
from pathlib import Path
from itertools import combinations
from unittest.mock import patch
import ten, tenfinal
from check import Formula, Solver
from extend import enrich
from points import source
from audit import arithmetic

def stage1(h):
    f=Formula()
    f.model(10,h,1)
    E,H=enrich(f,10,h)
    f.add(-E[0,4])
    return f

def report():
    for file,cases,build in (
        ('extend.log',[(4,0),(5,0)],lambda h,k:stage1(h)),
        ('ten1.log',[(4,0),(5,0),(5,1)],ten.model),
        ('ten3.log',[(4,0),(4,2),(4,3)],lambda h,k:tenfinal.profile(k)),
        ('ten4.log',[(4,1)],lambda h,k:tenfinal.profile(k))):
        seen=set()
        for row in Path(file).read_text(encoding='utf-8-sig').splitlines():
            if not row.startswith('10 '): continue
            n,h,k,ans,nv,nc,confl,sec=row.split()
            h,k=int(h),int(k)
            if (h,k) not in cases:continue
            assert ans=='unsat' and (h,k) not in seen
            f=build(h,k)
            assert (f.nv,len(f.cnf))==(int(nv),int(nc))
            assert all(0<abs(v)<=f.nv for clause in f.cnf for v in clause)
            print(file,'h',h,'branch',k,'UNSAT logged, rebuilt variables/clauses',nv,nc)
            seen.add((h,k))
        assert seen==set(cases)
    print('All nine required leaves are present. No independent UNSAT certificate check.')

def example():
    # Keep the directed, label and order clauses. Drop only the minimality
    # requirements on counts (point deletion, threshold selection and D>0).
    class Relaxed(Formula):
        def more(self,*_):pass
        def atmost(self,seq,k):
            if (len(seq),k) in [(16,4),(100,9)]:
                super().atmost(seq,k)
    es=[(4,2)]+[e for e in source() if e!=(0,5)]
    V=set(range(10))
    p=[set() for _ in V]
    q=[set() for _ in V]
    T=[{x} for x in V]
    val=[1]*10
    for x,y in es:
        p[y].add(x);q[x].add(y);T[y]|=T[x];val[y]+=val[x]
    R={i for i in V if T[i]-p[i]-{i}}
    assert len(es)==30 and max(val)==5 and len(R)==4
    assert sum(len(q[i]&R) for i in R)==4
    assert all(not ((T[i]-p[i]-{i})&R) for i in R)
    # Same topological tie-breaking as the search.
    labels=[]
    for S in R,V-R:
        A=S.copy()
        def priority(i):
            if i in R:return (len(p[i]),-len(q[i]),i)
            sends=[int(x not in p[i]) for x in labels[:4]]
            receives=[int(x not in q[i]) for x in labels[:4]]
            return (len(p[i]),sends,receives,i)
        while A:
            pick=min((i for i in A if not p[i]&A),key=priority)
            labels.append(pick)
            A.remove(pick)
    remap=[(labels.index(x),labels.index(y)) for x,y in es]
    assert all((i,4) in remap for i in range(4))
    with patch.object(ten,'Formula',Relaxed):
        f=ten.model(5,1)
    assumptions=[z if e in remap else -z for e,z in f.edges.items()]
    for x in range(4,10):
        for r in range(4):
            # Check the hidden-variable indexing used by extend.enrich.
            z=max(f.edges.values())+1+4*(x-4)+r
            hidden=labels[x] in T[labels[r]]-p[labels[r]]
            assumptions.append(z if hidden else -z)
    assumptions+=[f.order[e,g] for e,g in zip(remap,remap[1:])]
    with Solver(name='cadical195',bootstrap_with=f.cnf) as s:
        assert s.solve(assumptions=assumptions)
        assert f.decode(s.get_model())==remap
    print('Structural SAT model accepts the four-edge integer equality witness with exact labels.')
if __name__=='__main__':
    arithmetic()
    example()
    report()

