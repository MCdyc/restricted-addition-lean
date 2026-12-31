"""Replay the Lean history0 witness and verify its one-way component."""
from pathlib import Path
import re

file = Path(__file__).resolve().parents[2] / "outputs/RestrictedAdditionLean/RestrictedAddition/FourExamples.lean"
example = file.read_text(encoding="utf-8").split("def history0 : History :=")[1].split("theorem tight0")[0]
edges = [(int(x), int(y)) for x, y in re.findall(r"\((\d+),\s*(\d+)\)", example)]
V = set(range(10))
n, h = len(V), 5
T = [{i} for i in range(n)]
P = [{i} for i in range(n)]
value = [1] * n
used = set()
for i, j in edges:
    pair = frozenset((i, j))
    assert i in V and j in V and i != j and pair not in used
    used.add(pair)
    T[j].update(T[i])
    P[j].add(i)
    value[j] += value[i]
    assert value[j] <= h and len(T[j]) <= h
assert len(edges) == sum(min(i, h - 1) for i in range(n)) == 30
R = {i for i in V if T[i] != P[i]}
assert R == set(range(4))
assert sum(len((T[i] - P[i]) & R) for i in R) == 0
F = {(x, y) for x, y in edges if y not in T[x]}
assert set(edges) - F == {(2, 7), (1, 7), (3, 8)}
for i in V:
    seen = {i}
    for _ in V:
        seen |= {y for x, y in F if x in seen}
    assert seen == V
print("n=10, h=5, E=U=30, exceptions=0,1,2,3, H=0")
print("Removed:", sorted(set(edges) - F))
print("All vertices are in one forwardOnly SCC.")
