"""Audit the two robustness claims directly, including every fourth arc."""
from verify99 import A, B, BASE, H, G, changed, edges, q
from collections import Counter

def spine(rows, h):
    return all(bool(rows[y] >> x & 1) == (i % 2 == 0)
               for i, (x, y) in enumerate(zip(h, h[1:])))

def reserve(rows, z, incoming):
    return all(2 * sum(bool(rows[y] >> x & 1) if incoming else bool(rows[x] >> y & 1)
                       for y in z) >= len(z) for x in set(range(42)) - set(z))

pairs = [(([2,4,5,8,13,14,18,19], False), ([2,3,4,5,8,9,12,16,17,20], True)),
         (([2,6,8,13,16,19], False), ([0,3,5,7,10,11,15,18,19,21], False))]
for seed in A:
    counts = Counter()
    for edge in set(edges) - set(seed):
        rows = changed(BASE + seed + [edge])
        if spine(rows,H) and q.sig(rows,H) == (5,5,9):
            assert spine(rows,G)
            a,b,u = q.sig(rows,G)
            assert min(a,b) >= 5 and u >= 10
            counts['valid'] += 1
    print('A', seed, counts)
for seed, pair in zip(B,pairs):
    counts = Counter()
    for edge in edges:
        rows = changed(BASE + seed + [edge])
        survived = tuple(reserve(rows, *witness) for witness in pair)
        assert any(survived)
        counts[survived] += 1
    print('B', seed, counts)
