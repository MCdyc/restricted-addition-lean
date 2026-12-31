"""SAT search for the first counterexample with at most four exceptional rows and no indirect-only pair between them."""
import sys
sys.path.insert(0,'../mathlib')
from pysat.solvers import Solver
from itertools import combinations
from time import perf_counter

class Formula:
    def __init__(self):
        self.nv=1
        self.cnf=[[1]]
    def var(self):
        self.nv+=1
        return self.nv
    def add(self,*xs):
        if 1 not in xs:
            self.cnf.append([x for x in xs if x!=-1])
    def both(self,x,y):
        if x==-1 or y==-1 or x==-y:return -1
        if x==1:return y
        if y==1 or x==y:return x
        z=self.var()
        self.add(-z,x);self.add(-z,y);self.add(z,-x,-y)
        return z
    def either(self,x,y):
        return -self.both(-x,-y)
    def unary(self,seq,cap=1000):
        # kth entry is true iff strictly more than k literals hold
        ans=[]
        for x in seq:
            if x==-1:continue
            if len(ans)<cap:ans.append(-1)
            for j in range(len(ans)-1,-1,-1):
                ans[j]=self.either(ans[j],self.both(x,ans[j-1] if j else 1))
        return ans
    def more(self,a,b):
        left=self.unary(a)
        right=self.unary(b,len(left))
        self.add(left[0] if left else -1)
        for j,x in enumerate(right):
            self.add(-x,left[j+1] if j+1<len(left) else -1)
    def atmost(self,xs,k):
        a=self.unary(xs,k+1)
        if len(a)>k:self.add(-a[k])
    def model(self,n,h,maximal=True):
        V=range(n);R=range(4);L=range(4,n)
        pairs=list(combinations(V,2))
        edges={(i,j):self.var() if i<j or (i>=4 and j<4) else -1 for i in V for j in V}
        self.edges=edges
        for i in L:
            for j in R:self.add(-edges[i,j],-edges[j,i])
        hid={(i,j):(self.var() if i>=4 and j<4 else -1) for i in V for j in V}
        know={(i,j):(1 if i==j else self.either(edges[i,j],hid[i,j])) for i in V for j in V}
        for x in L:
            for y in R:self.add(-hid[x,y],-edges[x,y])
        # Label missing from incoming edges determines an exceptional row.
        for y in R:self.add(*(hid[x,y] for x in L))
        t=h-1
        allcost=[]; small={};low={};ov={};degrees={}
        for y in V:
            incoming=self.unary(edges[x,y] for x in V)
            widths=self.unary(know[x,y] for x in V)
            degrees[y]=incoming
            missing=self.unary(hid[x,y] for x in V)
            small[y]=-widths[h-1] if len(widths)>=h else 1
            low[y]=-widths[h] if len(widths)>h else 1
            ov[y]=widths[h:]
            cost=[]
            for j in range(max(t,len(missing))):
                miss=missing[j] if j<len(missing) else -1
                shortage=(-incoming[t-j-1] if len(incoming)>=t-j else 1) if j<t else -1
                cost.append(self.either(miss,shortage))
            allcost.append(cost)
        # sum of max(number hidden, h-1-indegree) is smaller than C(h,2)
        self.atmost([x for row in allcost for x in row],h*(h-1)//2-1)
        if maximal:
            if maximal==1:self.atmost(list(small.values()),h-2)
            self.atmost([-x for x in low.values()],n-h)
        for x in V:
            # Deleting a vertex and keeping h, then changing h to h-1, respectively.
            self.more([self.both(edges[x,y],low[y]) for y in V],
                allcost[x]+[self.both(hid[x,y],-low[y]) for y in V])
            self.more([self.both(edges[y,x],-small[y]) for y in V],ov[x]+
                [self.both(hid[x,y],-small[y]) for y in V]+
                [self.both(small[y],-self.either(edges[x,y],edges[y,x])) for y in V if y!=x])
        d=n-h
        budget=d*(d+1)//2-1
        absent=[-self.either(edges[u,v],edges[v,u]) for u,v in pairs]
        self.atmost(absent+[z for o in ov.values() for z in o],budget)
        self.atmost(list(small.values()),n-d-1-(n-2+d-1)//d)
        # Choose the smallest indegree among available sources in each part.
        for group in R,L:
            for i,j in combinations(group,2):
                block=[edges[k,j] for k in range(i,j)]
                for d,x in enumerate(degrees[i]):
                    self.add(*block,-x,degrees[j][d] if d<len(degrees[j]) else -1)
        # A single total order on all pairs including unused ones.
        self.order={}
        for a,b in combinations(pairs,2):
            z=self.var()
            for p in [a,a[::-1]]:
                for q in [b,b[::-1]]:
                    self.order[p,q]=z;self.order[q,p]=-z
        for a,b,c in combinations(pairs,3):
            u,v,w=self.order[a,b],self.order[b,c],self.order[c,a]
            self.add(-u,-v,-w);self.add(u,v,w)
        # A carrier contains every label necessarily propagated by the chosen order.
        active=[e for e in edges if edges[e]!=-1]
        C={}
        for e in active:
            x,y=e
            for z in V:
                if z==x:C[e,z]=edges[e]
                elif z==y or know[z,x]==-1 or know[z,y]==-1:C[e,z]=-1
                else:
                    a=C[e,z]=self.var()
                    self.add(-a,edges[e]);self.add(-a,know[z,x]);self.add(-a,know[z,y])
        for e in active:
            x,y=e
            # An overfull row must receive each direct parent at least twice.
            self.add(-edges[e],low[y],*(C[f,x] for f in active if f[1]==y and f[0]!=x))
            for j in V:
                if j==x or edges[y,j]==-1:continue
                f=y,j
                for z in V:
                    if z==j or z==y or C[e,z]==-1:continue
                    self.add(-C[e,z],-edges[f],-self.order[e,f],C[f,z])
        for y in R:
            for x in L:
                self.add(-hid[x,y],*(C[e,x] for e in active if e[1]==y and e[0]!=x))
        # Every triangle pointing cyclically must transmit an indirect-only pair,
        # which can only start in L and end in R. This follows from the order
        # clauses too, but explicit cuts accelerate propagation.
        for a,b,c in combinations(V,3):
            for u,v,w in [(a,b,c),(a,c,b)]:
                self.add(-edges[u,v],-edges[v,w],-edges[w,u],hid[u,w],hid[v,u],hid[w,v])
    def decode(self,solution):
        yes=set(solution)
        es=[e for e,z in self.edges.items() if z in yes]
        return sorted(es,key=lambda e:sum(self.order[f,e] in yes for f in es if e!=f))

def replay(n,h,es):
    lab=[{i} for i in range(n)]
    assert len({frozenset(e) for e in es})==len(es)
    for x,y in es:lab[y]|=lab[x]
    gap=len(es)-n*(h-1)+h*(h-1)//2-sum(max(len(a)-h,0) for a in lab)
    assert gap>0
    print("COUNTEREXAMPLE",n,h,gap,es,lab)
    sys.exit(1)

def solve(n,h,limit,maximal):
    start=perf_counter()
    f=Formula(); f.model(n,h,maximal)
    with Solver(name="cadical195",bootstrap_with=f.cnf) as s:
        if limit:
            s.conf_budget(limit); ok=s.solve_limited()
        else:ok=s.solve()
        if ok:replay(n,h,f.decode(s.get_model()))
        print(n,h,'open' if ok is None else 'unsat',f.nv,len(f.cnf),s.accum_stats()['conflicts'],round(perf_counter()-start,3),flush=True)

if __name__=='__main__':
    if len(sys.argv)==1:
        # Closed ranges. For d=5 only n=9 remains in the separate n<=9 result.
        for d in (3,4):
            for n in range(d+4,4*d+3):
                solve(n,n-d,0,2)
        solve(9,4,0,1)
    else:
        # Point checks. The upper derivative is always used. With both=1
        # additionally assume the threshold immediately below h is admissible.
        n,h,limit,both=map(int,sys.argv[1:])
        solve(n,h,limit,1 if both else 2)

