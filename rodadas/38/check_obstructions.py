"""Exhibit real tournaments whose vertex scores miss all old pivot intervals."""
from collections import Counter
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent

def cyclic(n, u, v):
    return 0 < (v-u) % n <= (n-1)//2

def joined(u,v):
    # Vertices 15..21 dominate 0..14. Each block is cyclic and regular.
    if u < 15 and v < 15:
        return cyclic(15,u,v)
    if u >= 15 and v >= 15:
        return cyclic(7,u-15,v-15)
    return u >= 15

hosts = {'15+7': joined, 'dual':lambda u,v:joined(v,u),
         'near-regular':lambda u,v:cyclic(23,u,v)}
scores = {}
for name, arc in hosts.items():
    assert all(not arc(i,i) for i in range(22))
    assert all(arc(u,v) != arc(v,u) for u in range(22) for v in range(u))
    scores[name] = [sum(arc(u,v) for v in range(22)) for u in range(22)]
assert Counter(scores['15+7']) == {7:15,18:7}
assert Counter(scores['dual']) == {14:15,3:7}
assert Counter(scores['near-regular']) == {10:11,11:11}

with (HERE/'shallow_witnesses.csv').open() as f:
    misses = [r for r in csv.DictReader(f) if r['pivot_verdict']=='outside']
counts = Counter()
for row in misses:
    pairs = [tuple(map(int,z.split('/'))) for z in row['in_out_by_vertex'].split()]
    assert len(pairs)==12 and int(row['shared_margin'])<0
    witness = next(name for name, d in scores.items()
                   if all(x<b or 21-x<a for x in d for a,b in pairs))
    counts[witness] += 1
assert counts=={'15+7':1,'dual':1,'near-regular':13}
print('Explicit 22-vertex tournaments avoiding all old pivot-degree tests:',dict(counts))
