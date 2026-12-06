"""Recount the finite certificates and the rooted estimates. Run with Python 3."""
from ast import literal_eval
from collections import deque
from itertools import combinations
from pathlib import Path
import math
import re

here = Path(__file__).resolve().parent
pinned = (here / 'Sumner_PinnedExample87.lean').read_text()
finite = (here / 'Sumner_SpineCertificates87.lean').read_text()
family = (here / 'Sumner_SpineFamily87.lean').read_text()


def lean_list(text, declaration):
    start = text.index('[', text.index(':=', text.index('def ' + declaration)))
    depth = 0
    for end in range(start, len(text)):
        depth += (text[end] == '[') - (text[end] == ']')
        if not depth:
            return literal_eval(text[start:end + 1])
    raise ValueError(declaration)


V = set(range(32))
P = set(range(9, 16))
host = (here.parent / '86' / 'Sumner_SevenParents86.lean').read_text()
rows = lean_list(host, 'hostRows')
out = [{z for z in V if mask >> z & 1} for mask in rows]
assert all(z not in out[z] for z in V)
assert all((z in out[y]) != (y in out[z]) for y, z in combinations(V, 2))
pred = [{z for z in P if i in out[z]} for i in V]
assert all(len(pred[v]) == len(P & out[v]) == 3 for v in P)
assert all(len(out[a] & out[b] & P) == len(pred[a] & pred[b]) == 1
           for a, b in combinations(P, 2))
missed = {triple for triple in combinations(sorted(P), 3)
          if not P.intersection(*(out[z] for z in triple))}
assert len(missed) == 28 and math.comb(7, 3) == 35
print('Seven eligible sites, 21 unique common successors by pair, 28 of 35 triples missed.')

old = (here.parent / '77' / 'Sumner_DoubleGate.lean').read_text()
tree = {(i, j) for i, mask in enumerate(lean_list(old, 'treeRows'))
        for j in range(17) if mask >> j & 1}
labels = [v for v in range(17) if v != 15]
pruning = {(i, j) for i in range(16) for j in range(16) if (labels[i], labels[j]) in tree}
assert len(tree) == 16 and len(pruning) == 15
good = lean_list(pinned, 'goodRows')
bad = lean_list(pinned, 'badRows')
spares = lean_list(pinned, 'spareSite')
for f in good + bad:
    v = f[8]
    assert len(f) == len(set(f)) == 16 and set(f) <= V
    assert v in P and all(f[j] in out[f[i]] for i, j in pruning)
    assert not pred[v].intersection(f) and out[v] <= set(f)
expected = {(v, z) for v in P for z in out[v] & P}
assert len(good) == len(spares) == 21 and {(f[8], f[9]) for f in good} == expected
choices = set()
for f, x in zip(good, spares):
    v, c = f[8], f[9]
    full = dict(zip(labels, f))
    full[9], full[15] = x, c
    assert x not in P | set(f)
    assert len(set(full.values())) == 17 and all(full[j] in out[full[i]] for i, j in tree)
    assert not pred[v].intersection(full.values())
    for a, b in combinations(sorted(pred[v]), 2):
        choices.add((v, a, b, c))
assert len(choices) == 63
assert len(bad) == 7 and {f[8] for f in bad} == P
for f in bad:
    assert out[f[8]] - set(f[:9]) == {f[14]}
    assert {(8, 14), (8, 15)} <= tree
print('21 positive copies check all 63 prescribed choices; 7 other cores have one slot for two leaves.')


def rooted_cost(arcs, root):
    graph = {z: set() for z in range(23)}
    for u, v in arcs:
        graph[u].add(v)
        graph[v].add(u)
    parent = {root: None}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in graph[u] - parent.keys():
            parent[v] = u
            queue.append(v)
    assert len(parent) == 23
    # Components of the forest whose arcs point towards the chosen root.
    incoming_branches = {u: v for u, v in arcs if parent[u] == v}
    groups = {}
    for u in set(incoming_branches) | set(incoming_branches.values()):
        sink = u
        while sink in incoming_branches:
            sink = incoming_branches[sink]
        groups.setdefault(sink, set()).add(u)
    internal = set(incoming_branches.values())
    gamma = sum(len(C) + len(C-internal) - 2 for C in groups.values())
    leaves = sum(len(neighbors) == 1 for neighbors in graph.values())
    assert leaves == 14
    return 23 + leaves + gamma - 1


given = set(lean_list(family, 'reference23'))
assert given == tree | {(17, 0), (18, 0), (19, 0), (8, 20), (8, 21), (8, 22)}
reversals = lean_list(family, 'reversedEdge')
graphs = re.search(r'def catalogue .*? := \(\[([^\]]+)', family).group(1).split(', ')
thresholds = lean_list(family, 'thresholds')
assert (3, 4) not in reversals
scores = []
for (a, b), name, M in zip(reversals, graphs, thresholds):
    arcs = set(lean_list(finite, name + ' :'))
    assert arcs == given - {(a, b)} | {(b, a)}
    assert re.search(r'theorem flip\d+_bound : Universal \(edge '+name+r'\) '+str(M)+r' :=', finite)
    reverse = {(v, u) for u, v in arcs}
    scores.append(min(rooted_cost(D, root) for D in [arcs, reverse] for root in range(23)))
assert thresholds == [36,38,36,36,36,37,39]
assert scores == [47,48,46,46,46,48,48]
print('Seven individual reversals in spine order, r=s=3, n=23, target=44.')
print('Rooted Dross–Havet estimates:', scores, 'and certified pivot bounds:', thresholds)
