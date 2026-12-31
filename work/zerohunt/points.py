"""Check exact Gate.Points and last-contact obstructions in H=0 histories."""
from itertools import permutations, combinations
from pathlib import Path
import re
def source():
    code = (Path(__file__).parent/'../forward-only/forced.py').read_text(encoding='utf-8-sig')
    return [tuple(map(int, g)) for g in re.findall(r'(\d+)>(\d+)',code.split('"""')[3])]
def close(V,edges):
    seen={i:{i} for i in V}
    for x,y in edges: seen[y].add(x)
    for v in V:
        for i in V:
            if v in seen[i]: seen[i]|=seen[v]
    return seen
def check(es,n=10,h=5,maxpairs=4,show=False):
    V=set(range(n))
    used=set()
    T=[{i} for i in V]
    P=[{i} for i in V]
    cargo={}
    val=[1]*n
    for x,y in es:
        key=frozenset((x,y))
        assert key<=V and len(key)==2 and key not in used
        used.add(key)
        cargo[x,y]=T[x].copy()
        T[y]|=T[x]
        val[y]+=val[x]
        if len(T[y])>h:return
        P[y].add(x)
    R={i for i in V if T[i]!=P[i]}
    if len(R)!=4 or any((T[i]-P[i])&R for i in R):return
    E={(x,y) for x,y in es if x in R and y in R}
    if len(E)>maxpairs:return
    F=[(x,y) for x,y in es if y not in T[x]]
    if any(s!=V for s in close(V,F).values()):return
    L=V-R
    zones={i:set() for i in R}
    roots={i:[] for i in R}
    for j,(p,y) in enumerate(es):
        if p in L and y in R:
            cone=close(L,[(a,b) for a,b in es[j+1:] if a in L and b in L])[p]
            roots[y].append((p,cone))
            zones[y]|=cone
    def points(a,b):
        if (b,a) in E:return False
        # Once all late reverse contacts are avoided, later cuts can only add Cargo.
        last=max((j for j,(_,cone) in enumerate(roots[a]) if b not in T[a]
                  and any((b,x) in es for x in cone)),default=-1)
        labels=set()
        for p,_ in roots[a][:last+1]:labels|=cargo[p,a]&L
        return any(labels<=T[x] for x in zones[b]|{b})
    directed={(a,b) for a,b in permutations(R,2) if points(a,b)}
    assert all((a,b) in directed or (b,a) in directed for a,b in combinations(R,2))
    def last_contact(a,b):
        if (a,b) in E:return True
        if (b,a) in E:return False
        for x,y in reversed(es):
            if x==a and y in zones[b]:return True
            if x==b and y in zones[a]:return False
        return True
    contacts={(a,b) for a,b in permutations(R,2) if last_contact(a,b)}
    assert contacts<=directed
    blocked={(a,b) for a,b in permutations(R,2) if (b,a) not in directed}
    def works(order):return all(pair in directed for pair in combinations(order,2))
    if any(works(order) for order in permutations(R)):return
    if show:
        print('n h E U',n,h,len(es),sum(min(i,h-1) for i in V))
        print('integer rows',val,'max width',max(map(len,T)))
        print('R',R,'H=0, forwardOnly SCC, direct',sorted(E))
        print('hidden',{i:T[i]-P[i] for i in R})
        print('zones',zones)
        print('mandatory directions under Gate.Points',sorted(blocked))
        print('mandatory directions by direct pairs and latest contacts',
              sorted((a,b) for a,b in permutations(R,2) if (b,a) not in contacts))
        print('edges', ' '.join(f'{x}>{y}' for x,y in es))
    return len(E),max(val)
def neighbors(es,n=10):
    for j in range(len(es)):
        yield es[:j]+es[j+1:]
def grow(es,n=10):
    used=set(es)|{(y,x) for x,y in es}
    for e in permutations(range(n),2):
        if e not in used:
            for k in range(len(es)+1):yield es[:k]+[e]+es[k:]
if __name__=='__main__':
    es=source()
    assert check(es,maxpairs=5,show=True)
    # Replace one operation and move its new occurrence to the front.
    # Here 5 can hit the zone of 1 via 5>9. To point from 1 to 5, the
    # prefix would have to include 9>1. But 9 cannot reach either 5
    # or its sole ordinary zone point 2, so the cargo test fails.
    witness=[(4,2)]+[edge for edge in es if edge!=(0,5)]
    assert len(witness)==sum(min(i,4) for i in range(10))==30
    assert check(witness,show=True)==(4,5)
    results={}
    for ft in neighbors(es):
        for fs in grow(ft):
            q=check(fs)
            if q:results[q]=results.get(q,0)+1
    print('number of successful one-edge replacements (including choice of position)',
          sorted(results.items()))

