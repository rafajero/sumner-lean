"""Change the deleted leaf while keeping the same full copy and reserved pair."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

g = run_path(str(Path(__file__).resolve().parents[1] / '87' / 'verify87.py'))
P, V, out, tree = (g[k] for k in ('P', 'V', 'out', 'tree'))
leaves = [w for w in range(17) if sum(w in e for e in tree) == 1]
hits = {w: 0 for w in leaves}
for f, x in zip(g['bad'], [0, 19, 1, 0, 3, 0, 8]):
    full = dict(zip(g['labels'], f))
    full[3], full[15] = x, f[3]
    assert all(full[b] in out[full[a]] for a, b in tree)
    for pair in combinations(g['pred'][f[8]], 2):
        assert not set(pair).intersection(full.values())
        for w in leaves:
            a, b = next(e for e in tree if w in e)
            for z in pair:
                h = {**full, w: z}
                if h[b] in out[h[a]]:
                    assert len(set(h.values())) == 17 and all(h[j] in out[h[i]] for i,j in tree)
                    hits[w] += 1
print('Leaf labels and successful single-reserve substitutions (42 trials each):', hits)
assert hits[14] == hits[15] == 0 and hits[16] == 42
assert hits == {9:42,10:42,11:0,12:0,13:0,14:0,15:0,16:42}
def reserve(vertices, relation, Z, j):
    return all(sum(relation(x,y) for y in Z) >= j for x in vertices-set(Z))
assert all(reserve(V,lambda x,y:y in out[x],P-{t},3) for t in P)
# Double each site. The original beats its twin; cross-fiber arcs follow P.
H = set(range(14))
def arc(x,y):
    i,k = x % 7,y % 7
    return k+9 in out[i+9] if i != k else x < y
base = set(range(7))
assert all(arc(x,y) != arc(y,x) for x,y in combinations(H,2))
assert all(any(arc(x,z) and arc(y,z) for z in base) for x,y in combinations(H,2))
assert not any(reserve(H,arc,base-{t},3) for t in base)
for j in (1,2,3):
    valid = [Z for Z in combinations(sorted(H),2*j) if reserve(H,arc,Z,j)]
    print('Double of seven: j, count, first reserve:',j,len(valid),valid[:1])
assert sum(sum(y not in P for y in out[x]) for x in P) == 3
assert [sum(reserve(H,arc,Z,j) for Z in combinations(sorted(H),2*j))
        for j in (1,2,3)] == [0,14,56]
