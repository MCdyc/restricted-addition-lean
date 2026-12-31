"""Pure Python replay of the eight-vertex example. No SAT solver required."""
from itertools import combinations

V = frozenset(range(8))
ES = [(4,0),(1,2),(3,7),(4,3),(6,4),(5,6),(0,5),(7,0),(1,7),
      (1,6),(3,1),(4,1),(2,7),(2,6),(4,2),(5,4),(3,5),(0,3)]

def replay(S, es=ES):
    T = {v: {v} for v in S}
    steps = 0
    for x, y in es:
        if x in S and y in S:
            T[y].update(T[x])
            steps += 1
    return T, steps

def gap(S, h, es=ES):
    T, steps = replay(S, es)
    return (steps - sum(min(j, h-1) for j in range(len(S)))
            - sum(max(len(T[i])-h, 0) for i in S))

assert len(ES) == len({frozenset(e) for e in ES}) == 18
assert all(x in V and y in V and x != y for x,y in ES)
T, _ = replay(V)
assert all(len(T[i]) == 4 for i in V)
assert gap(V, 4) == 0
hidden = {(x,y) for y in V for x in T[y] if x != y and (x,y) not in ES}
R = {y for x,y in hidden}
H = {(x,y) for x,y in hidden if x in R}
assert R == set(range(6)) and len(H) == 3
print('rows', T, 'hidden', sorted(hidden), 'internal', sorted(H))

reverse, _ = replay(V, reversed(ES))
for x,y in combinations(V, 2):
    if (x,y) not in ES and (y,x) not in ES:
        assert x in reverse[y] and y in reverse[x]

for m in range(9):
    for A in combinations(V, m):
        S = frozenset(A)
        assert max(gap(S,k) for k in range(1,9)) <= -int(m==7)
        if 0 < m < 8:
            crossing = sum((i in S)!=(j in S) for i,j in ES)
            assert crossing > sum(len(T[i] - S) for i in S)
print('best gaps after deleting one vertex', [max(gap(V-{i},k) for k in range(1,9)) for i in range(8)])

# This is a set-union example. Repeated labels are counted only once.
values = [1]*8
for x,y in ES:
    values[y] += values[x]
print('uncapped integer addition gives', values)
assert max(values)>4

# It does not forbid adding an edge with a unit of overflow, or flipping an edge.
ins = [(4,7)] + ES
assert gap(V,4,ins)==0
assert max(map(len,replay(V,ins)[0].values())) == 5
alt = ES[:-1]+[(3,0)]
assert gap(V,4,alt)==0
print('after reversing the last edge',replay(V,alt)[0])
