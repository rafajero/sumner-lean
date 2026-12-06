"""Check the published masks and embeddings independently of Lean. Run with Python 3."""
from ast import literal_eval
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
host_file = (here / 'Sumner_SevenParents86.lean').read_text()
old_file = (here.parent / '82' / 'Sumner_ThreeMoveHost.lean').read_text()
tree_file = (here.parent / '77' / 'Sumner_DoubleGate.lean').read_text()
V = set(range(32))
pairs = set(combinations(sorted(V), 2))


def value(text, prefix):
    start = text.index('[', text.index(':=', text.index(prefix)))
    end = start
    depth = 0
    while end < len(text):
        if text[end] == '[':
            depth += 1
        elif text[end] == ']':
            depth -= 1
        end += 1
        if not depth:
            return literal_eval(text[start:end])
    raise ValueError(prefix)


def decode(row):
    return {v for v in V if row >> v & 1}


def indeg(arcs, x):
    return sum(x in row for row in arcs)


rows = value(host_file, 'def hostRows')
arcs = list(map(decode, rows))
cycle = list(range(9, 32)) + [0, 4, 2, 1, 3, 6, 5, 7, 8]
B, A = cycle[:7], cycle[7:]
flips = {(5, 0), (6, 0), (6, 1)}
for i, x in enumerate(B):
    for j, y in enumerate(B):
        assert (y in arcs[x]) == ((j - i) % 7 in (1, 2, 4))
    for j, y in enumerate(A):
        assert (y in arcs[x]) == ((i, j) in flips)
for i, x in enumerate(A):
    for j, y in enumerate(A):
        assert (y in arcs[x]) == (1 <= (j - i) % 25 <= 12)
assert all(x not in arcs[x] for x in V)
assert all((y in arcs[x]) != (x in arcs[y]) for x, y in pairs)
for x in V:
    route = [v for v in cycle if v != x]
    assert all(route[(i + 1) % 31] in arcs[u] for i, u in enumerate(route))
assert len(arcs[9]) == 3
assert all({x for x in V if indeg(arcs, x) >= cutoff} == set(B) for cutoff in (18, 19))

tree = list(map(decode, value(tree_file, 'def treeRows')))
labels = [v for v in range(17) if v != 15]
assert tree[15] == set() and {v for v in range(17) if 15 in tree[v]} == {8}
edges = {(i, j) for i, u in enumerate(labels) for j, v in enumerate(labels) if v in tree[u]}
assert {i for i in range(16) if (i, 8) in edges} == {7, 15}
free_rows = value(host_file, 'def freeRows')
witnesses = value(host_file, 'def copyRows')
assert len(witnesses) == len(free_rows) == 15
assert {f[8] for f in witnesses} == set(B)
certified = set()
for f, mask in zip(witnesses, free_rows):
    free = V - set(f)
    assert len(free) == 16 and all(f[j] in arcs[f[i]] for i, j in edges)
    assert decode(mask) == free and arcs[f[8]].isdisjoint(free)
    for a, b in combinations(sorted(free), 2):
        leaf = next(i for i in [9, 10] if f[i] in arcs[f[8]])
        x = min((arcs[f[0]] & free) - {a, b})
        original = dict(zip(labels, f))
        original[15], original[leaf] = f[leaf], x
        assert len(set(original.values())) == 17 and a not in original.values() and b not in original.values()
        assert all(original[v] in arcs[original[u]] for u, row in enumerate(tree) for v in row)
        certified.add((a, b))
assert certified == pairs
print('32 sites, robust after each deletion. Exactly seven eligible high sites at cutoffs 18 and 19.')
print('15 labelled blocked prunings cover 496/496 unordered reserved pairs.')
print('496/496 pairs also admit a one-leaf repair of that pruning, preserving both reservations.')

old = list(map(decode, value(old_file, 'def hostRows')))
assert old[0] & old[3] == {5} and indeg(old, 5) == 9
for cutoff in (18, 19):
    high = {v for v in V if indeg(old, v) >= cutoff}
    separators = {(a, b) for a, b in pairs if not (old[a] & old[b] & high)}
    assert len(separators) == 22 and (0, 3) in separators
print('R82 has 22/496 separating pairs at both cutoffs; pair (0, 3) has sole common successor 5, indegree 9.')
