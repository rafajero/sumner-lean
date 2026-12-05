"""Check the two-cycle witness independently of Lean using the oriented tree and tournament."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import re

SITES = set(range(32))
CORE = tuple(range(9))
MOBILE = (1, 3, 4, 5, 7)
PINS = set(CORE) - set(MOBILE)
PARENTS = (0, 0, 0, 2, 6, 8, 8, 8)
OUT = (True, True, False, False, False, True, True, False)
INNER = ((1, 0), (2, 1), (2, 3), (3, 4), (5, 4), (6, 5), (6, 7), (7, 8))
ARCS = INNER + tuple((p, l) if b else (l, p) for l, (p, b) in enumerate(zip(PARENTS, OUT), 9))


def tournament():
    arcs = set()
    for u, allowed in [(2, {1, 3}), (6, {5, 7}), (0, {4, 9, 10}), (8, {4, 9, 10, 11})]:
        for v in SITES - PINS:
            arcs.add((u, v) if v in allowed else (v, u))
    for u in (3, 5):
        arcs.add((u, 4))
        arcs.update((v, u) for v in range(9, 32))
    for u in (1, 7):
        arcs.add((4, u))
        arcs.update((u, v) for v in range(9, 32))
    order = [*range(9, 32), 0, 4, 2, 1, 3, 6, 5, 7, 8]
    arcs.update((u, order[(i + d) % 32]) for i, u in enumerate(order) for d in (1, 2))
    for u, v in combinations(sorted(SITES), 2):
        if (u, v) not in arcs and (v, u) not in arcs:
            arcs.add((u, v) if v - u <= 16 else (v, u))
        assert ((u, v) in arcs) != ((v, u) in arcs)
    assert len(arcs) == 496
    return [{v for u, v in arcs if u == i} for i in range(32)]


def reach(root, vertices, adjacency):
    seen, todo = {root}, [root]
    while todo:
        for v in (adjacency[todo.pop()] & vertices) - seen:
            seen.add(v)
            todo.append(v)
    return seen


def check_profile(host, verify_rows=True):
    tree = [{v for u, v in ARCS if u == i} for i in range(17)]
    nodes = set(range(17))
    indeg = [{j for j in nodes if i in tree[j]} for i in nodes]
    edges = [a | b for a, b in zip(tree, indeg)]
    assert len(ARCS) == 16 and reach(0, nodes, edges) == nodes
    assert {i for i in nodes if len(edges[i]) == 1} == set(range(9, 17))
    assert 10 <= 17 and 4 < 8 and 17 + 4 <= 3 * 8 and 5 <= 17 - 8 and 32 == 2 * 17 - 2
    connected = 0
    for four in combinations(range(17), 4):
        group = set(four)
        if reach(four[0], group, edges) != group:
            continue
        connected += 1
        outside = nodes - group
        while outside:
            piece = reach(min(outside), outside, edges)
            if not (all(len(tree[i]) == 1 for i in piece) or all(len(indeg[i]) == 1 for i in piece)):
                break
            outside -= piece
        else:
            raise AssertionError(('admissible four-set', four))
    rev = [{j for j in SITES if i in host[j]} for i in range(32)]
    for e in [None, *range(32)]:
        live = SITES - {e}
        assert reach(min(live), live, host) == reach(min(live), live, rev) == live
    assert len(host[0]) == 6 and len(host[0]) not in (15, 16)
    source = Path(__file__).with_name('Sumner_DoubleGate.lean').read_text()
    for name, rows in ([('treeRows', tree), ('hostRows', host)] if verify_rows else []):
        raw = re.search(r'def ' + name + r' : List ℕ := \[([^\]]+)\]', source).group(1)
        assert [int(s) for s in raw.split(',')] == [sum(1 << j for j in row) for row in rows]
    return connected


def pool(host, available):
    return [{v for v in available if (v in host[p] if sign else p in host[v])}
            for p, sign in zip(PARENTS, OUT)]


def matching(rows):
    owner = {}
    def augment(i, visited):
        for v in sorted(rows[i]):
            if v in visited:
                continue
            visited.add(v)
            if v not in owner or augment(owner[v], visited):
                owner[v] = i
                return True
        return False
    for i in range(len(rows)):
        augment(i, set())
    return len(owner)


def detached_cycles(mapping):
    missing, = set(CORE) - set(mapping)
    remaining = set(MOBILE)
    x = missing
    while x in remaining:
        remaining.remove(x)
        x = mapping[x]
    assert x not in CORE
    lengths = []
    while remaining:
        start = min(remaining)
        u, length = start, 0
        while u in remaining:
            remaining.remove(u)
            u = mapping[u]
            length += 1
        assert u == start
        if length >= 2:
            lengths.append(length)
    return tuple(sorted(lengths))


def check_twin(original):
    twin = [row.copy() for row in original]
    for z in range(12, 32):
        twin[1].remove(z)
        twin[z].add(1)
    check_profile(twin, verify_rows=False)
    # Equality of all leaf rows on the whole host implies equality after
    # restriction to arbitrary free sets with these four parent images.
    assert pool(original, SITES) == pool(twin, SITES)
    legal, complete = [], []
    for a, b, w, c, d in permutations(sorted(SITES - PINS), 5):
        if a not in twin[2] or b not in twin[2] or c not in twin[6] or d not in twin[6]:
            continue
        g = (0, a, 2, b, w, c, 6, d, 8)
        if all(g[v] in twin[g[u]] for u, v in INNER):
            legal.append(g)
            if matching(pool(twin, SITES - set(g))) == 8:
                complete.append(g)
    assert set(legal) == {CORE, *((0, 3, 2, 1, z, 7, 6, 5, 8) for z in (9, 10, 11))}
    assert not complete
    witness = (9, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 0, 14, 15, 10, 11, 16)
    assert len(set(witness)) == 17 and all(witness[v] in twin[witness[u]] for u, v in ARCS)
    assert {i for i in CORE if witness[i] != i} == {0}
    print('Modified host, same labelled leaf rows on all 32 sites. Of 11,793,600 pinned injections, four legal, zero complete.')
    print('Moving parent 0 to 9 suffices and all eight other core labels stay put.')


def run():
    host = tournament()
    hearts = check_profile(host)
    outside = SITES - set(CORE)
    board = pool(host, outside)
    assert matching(board) == 7
    bad = [s for n in range(9) for s in combinations(range(8), n)
           if len(set().union(*(board[l] for l in s))) < n]
    assert bad == [(0, 1, 5, 6)]
    assert {v for v in MOBILE if matching(pool(host, outside | {v})) == 8} == {4}
    assert {z for z in outside if matching(pool(host, outside - {z})) == 7} == set(range(12, 32))
    # All injections of the five mobile labels into the 28 sites outside the pins.
    total = 0
    legal = []
    complete = []
    for a, b, w, c, d in permutations(sorted(SITES - PINS), 5):
        total += 1
        if (a not in host[2] or b not in host[2] or c not in host[6] or d not in host[6]):
            continue
        g = (0, a, 2, b, w, c, 6, d, 8)
        if all(g[v] in host[g[u]] for u, v in INNER):
            legal.append(g)
            if matching(pool(host, SITES - set(g))) == 8:
                complete.append(g)
    switched = lambda z: (0, 3, 2, 1, z, 7, 6, 5, 8)
    assert total == 11793600
    assert set(legal) == {CORE, *(switched(z) for z in outside)}
    assert set(complete) == {switched(z) for z in range(12, 32)}
    # Independently generate all one-site replacements, irrespective of both endpoints,
    # labelled occupants and cycle count. Compare against the full enumeration.
    counts, good, full = Counter(), Counter(), Counter()
    for x in MOBILE:
        for z in outside:
            targets = (set(MOBILE) - {x}) | {z}
            for assignment in permutations(sorted(targets)):
                g = list(CORE)
                for i, v in zip(MOBILE, assignment):
                    g[i] = v
                k = len(detached_cycles(g))
                counts[k] += 1
                if tuple(g) in legal:
                    good[k] += 1
                if tuple(g) in complete:
                    full[k] += 1
                    assert detached_cycles(g) == (2, 2)
    assert sum(counts.values()) == 13800 and good == {2: 23} and full == {2: 20}
    print(f'{total:,} labelled pinned injections: {len(legal)} legal, {len(complete)} complete.')
    print(f'All 13,800 one-site maps by number of detached cycles: {dict(sorted(counts.items()))}.')
    print(f'Legal one-site maps: {dict(good)}. Full one-site maps: {dict(full)}. Both cycles are transpositions.')
    print('Rank 7/8. Only deficient tree leaves: 9,10,14,15. Movable origin 4, twenty exits 12..31.')
    print(f'H3: {hearts} connected four-sets, no admissible heart; all 32 single-vertex deletions strongly connected.')
    check_twin(host)


if __name__ == '__main__':
    run()
