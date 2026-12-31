"""An integer equality example with a forced cycle on the four exceptions."""

sequence = """7>2 4>7 6>7 4>6 8>6 5>6 3>4 3>9 3>7 1>4
              5>3 1>3 0>6 8>4 0>4 9>1 0>9 5>9 8>3 0>3
              0>5 2>5 0>2 8>2 8>5 8>9 8>0 1>0 8>7 1>8"""
edges = [tuple(map(int, e.split(">"))) for e in sequence.split()]
V = set(range(10))
T = [{i} for i in range(10)]
P = [{i} for i in range(10)]
v = [1] * 10
used = set()
for x, y in edges:
    pair = frozenset([x, y])
    assert pair <= V and len(pair) == 2 and pair not in used
    used.add(pair)
    T[y] |= T[x]
    P[y].add(x)
    v[y] += v[x]
    assert len(T[y]) <= v[y] <= 5
assert len(edges) == sum(min(j, 4) for j in V) == 30
R = {i for i in V if T[i] != P[i]}
assert R == {1, 8, 0, 5}
assert all(not ((T[i] - P[i]) & R) for i in R)
F = {(x, y) for x, y in edges if y not in T[x]}
assert set(edges) - F == {(1, 3), (0, 9), (8, 3), (0, 3), (8, 9)}
for i in V:
    seen = {i}
    for _ in V:
        seen |= {y for x, y in F if x in seen}
    assert seen == V
direct = {(x, y) for x, y in edges if x in R and y in R}
assert direct == {(1, 8), (8, 0), (0, 5), (1, 0), (8, 5)}
zones = {i: set() for i in R}
for step, (p, i) in enumerate(edges):
    if p in R or i not in R:
        continue
    cone = {p}
    for _ in V:
        cone |= {x for x, y in edges[step+1:] if x not in R and y in cone}
    zones[i] |= cone
assert zones == {1: {9}, 5: {2}, 8: set(), 0: set()}
assert (5, 9) in edges and (1, 2) not in edges
print("n=10, h=5, E=U=30, H=0, integer maximum=", max(v))
print("All vertices are in one forwardOnly SCC.")
print("Forced directed cycle on the four exceptions: 1 -> 8 -> 0 -> 5 -> 1.")
