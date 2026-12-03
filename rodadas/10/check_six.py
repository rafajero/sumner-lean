"""Exhaustively check the attachment condition on labelled tournaments of order six."""
from itertools import combinations

vertices = range(6)
edges = list(combinations(vertices, 2))
checked = 0
minimum = len(vertices)
for mask in range(1 << len(edges)):
    outgoing = [set() for _ in vertices]
    for i, (a, b) in enumerate(edges):
        if mask & (1 << i):
            a, b = b, a
        outgoing[a].add(b)

    possible = set()
    for c in vertices:
        for p in outgoing[c]:
            for g in outgoing[p] - {c}:
                if len(outgoing[c] - {p, g}) >= 2:
                    possible.add(g)
    assert len(possible) >= 4
    if len(possible) < minimum:
        minimum = len(possible)
    checked += 1

assert minimum == 4
print(f"Checked {checked} labelled tournaments on six vertices.")
print(f"Minimum number of possible attachment vertices: {minimum}.")
