"""Order-17 tests for leaf matching after the slide 1 -> old 2.
Uses the two-parent data and the independent matching implementation from round 71.
"""
from collections import Counter, deque
from itertools import combinations, product, permutations
from pathlib import Path
import sys
import re

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '71'))
from verify17 import CORE, N, PATH, case, candidates, component, embedding, matching, profile

TEST_SITES = (10, 11, 12, 13, 14, 16)
DEMANDS = (3, 2, 2)
FIXED = {0, *range(3, 10)}


def put(host, u, v):
    host[v].discard(u)
    host[u].add(v)


def variant(wider, allowed, destinations, tight9=False):
    """B may initially gain one extra joint site. Control the two links at 2 and 3."""
    edges, host = case(False)
    if wider:
        put(host, 1, 12)
        put(host, 13, 1)
    for v in range(10, N):
        put(host, v, 2) if v in allowed else put(host, 2, v)
    for v in TEST_SITES:
        put(host, v, 3) if v in destinations else put(host, 3, v)
    if tight9:
        for v in range(10, N):
            if v not in (14, 15):
                put(host, v, 9)
    return edges, host


def mask(sites):
    return sum(1 << z for z in sites)


def grouped_rank(pools):
    """Min of unselected demands plus the size of the selected groups' union."""
    best = sum(DEMANDS)
    for J in range(1, 8):
        union, missing = 0, 0
        for i in range(3):
            if J & (1 << i):
                union |= pools[i]
                missing += DEMANDS[i]
        best = min(best, sum(DEMANDS) - missing + union.bit_count())
    return best


def pools_at(host, a, b, p, free):
    return (mask(host[a] & free), mask({v for v in free if b in host[v]}), mask(host[p] & free))


def direct_rank(pools):
    groups = [{v for v in range(N) if bits & (1 << v)} for bits in pools]
    return len(matching([s for g, s in enumerate(groups) for _ in range(DEMANDS[g])]))


def round_profile(host):
    vertices = set(range(N))
    inverse = [{x for x in vertices if y in host[x]} for y in range(N)]
    for removed in (None, *range(N)):
        alive = vertices - {removed}
        base = min(alive)
        if component(base, alive, host) != alive or component(base, alive, inverse) != alive:
            return False
    return any(len(row) not in (15, 16) for row in host)


def inspect(host):
    sites = set(range(N)) - FIXED - {2}
    geometric = {z for z in sites if 2 in host[z] and 3 in host[z]}
    old = pools_at(host, 0, 1, 9, set(range(N)) - set(CORE))
    board = pools_at(host, 0, 2, 9, sites)
    m, k = grouped_rank(old), grouped_rank(board)
    assert direct_rank(old) == m and direct_rank(board) == k
    scores = {}
    for z in sorted(geometric):
        after = tuple(s & ~(1 << z) for s in board)
        score = grouped_rank(after)
        assert direct_rank(after) == score and k-1 <= score <= k
        scores[z] = score
    return m, k, scores


def census():
    # Every site has one of three states: outside P, in P only, or in P and E.
    counts = Counter()
    examples = {}
    tested = profiled = total_ends = 0
    seen = set()
    for wider, tight9 in product((False, True), repeat=2):
        for assignment in product(range(3), repeat=len(TEST_SITES)):
            allowed = {v for v, s in zip(TEST_SITES, assignment) if s}
            ends = {v for v, s in zip(TEST_SITES, assignment) if s == 2}
            edges, host = variant(wider, allowed, ends, tight9)
            tested += 1
            matrix = tuple(map(mask, host))
            assert matrix not in seen
            seen.add(matrix)
            if not round_profile(host):
                continue
            profiled += 1
            m, k, scores = inspect(host)
            assert set(scores) == ends
            total_ends += len(ends)
            if not ends:
                outcome = 'no_destination'
            elif k <= m:
                outcome = 'no_provisional_gain'
            elif k >= m + 2:
                outcome = 'gain_for_every_destination'
            elif max(scores.values()) <= m:
                outcome = 'critical_all_blocked'
            elif min(scores.values()) > m:
                outcome = 'critical_all_win'
            else:
                outcome = 'critical_mixed'
            counts[outcome] += 1
            examples.setdefault(outcome, (wider, tight9, sorted(allowed), sorted(ends), m, k, scores))
    profile(edges, variant(True, set(TEST_SITES), {13, 14}, True)[1])
    print('constructed', tested, 'satisfy residual filters', profiled, 'compatible destinations tested', total_ends)
    for key in sorted(counts):
        print(key, counts[key], 'first example', examples[key])
    assert (tested, profiled, total_ends) == (2916, 1943, 4212)
    assert counts == dict(no_destination=127, no_provisional_gain=56, gain_for_every_destination=1032,
                          critical_all_blocked=344, critical_all_win=316, critical_mixed=68)
    return counts


def pinned_host(last=8):
    edges, host = case(False)
    for v in range(13, N):
        put(host, v, 2)
    for r in range(3, last + 1):
        for v in (*range(r-1), *range(10, N)):
            put(host, r, v) if r % 2 else put(host, v, r)
    return edges, host


def score(host, f):
    return grouped_rank(pools_at(host, f[0], f[1], f[9], set(range(N)) - set(f)))


def single_steps(host, f):
    for j in range(10):
        for v in sorted(set(range(N)) - set(f)):
            if all((u != j or f[w] in host[v]) and (w != j or v in host[f[u]]) for u, w in PATH):
                yield (*f[:j], v, *f[j+1:])


def deep_obstruction():
    edges, host = pinned_host()
    assert profile(edges, host)[0] == 29
    # All single-vertex transitions, including decreases and all ten core labels.
    queue = deque([CORE])
    seen = {CORE}
    while queue:
        f = queue.popleft()
        for other in single_steps(host, f):
            if other not in seen:
                seen.add(other)
                queue.append(other)
    assert seen == {(a, *range(1, 10)) for a in (0, 10, 11, 12)}
    levels = {f[0]: score(host, f) for f in sorted(seen)}
    assert levels == {0: 5, 10: 5, 11: 5, 12: 4}
    # Exhaust every change of exactly two distinct labels from the initial embedding.
    pairs = Counter()
    for i, j in combinations(range(10), 2):
        sites = (set(range(N)) - set(CORE)) | {i, j}
        for x, y in permutations(sorted(sites), 2):
            if x == i or y == j:
                continue
            f = list(CORE)
            f[i], f[j] = x, y
            if all(f[w] in host[f[u]] for u, w in PATH):
                result = score(host, f)
                assert result == len(matching(candidates(edges, host, f)))
                pairs[i, j, result] += 1
    assert pairs == {(7, 8, 6): 6, (7, 9, 5): 1}
    middle = (0, 1, 2, 3, 4, 5, 6, 8, 26, 9)
    full = (7, 1, 2, 3, 4, 5, 6, 8, 26, 9, 15, 14, 13, 12, 0, 11, 10)
    assert score(host, middle) == 6 and embedding(edges, host, full)
    assert all(full[v] in host[full[u]] for u, v in PATH)
    print('single-move component, initial image of 0 -> rank', levels)
    print('all two-label changes from identity (i,j,rank) -> count', sorted(pairs.items()))
    print('gain sequence', 5, score(host, middle), score(host, full[:10]))


def named_cases():
    # Round 71, C, and a variant with both successful and unsuccessful destinations.
    edges, C = pinned_host(2)
    m, k, results = inspect(C)
    assert m == 5 and k == 7 and results == {z: 7 for z in range(20, 32)}
    print('C: old, provisional, fixed-site score histogram', m, k, sorted(Counter(results.values()).items()))
    _, mixed = variant(True, set(TEST_SITES), {13, 14}, True)
    profile(edges, mixed)
    assert inspect(mixed) == (6, 7, {13: 7, 14: 6})
    print('critical case: old 6, provisional 7, destination 13 -> 7, destination 14 -> 6')
    _, blocked = variant(False, {12}, {12}, False)
    profile(edges, blocked)
    assert inspect(blocked) == (5, 6, {12: 5})
    print('blocked case: old 5, provisional 6, unique destination 12 -> 5')


def check_lean_tables():
    source = (Path(__file__).parent / 'Sumner_Exchange17.lean').read_text()
    relatives = [('deep', pinned_host()[1]),
                 ('mixed', variant(True, set(TEST_SITES), {13, 14}, True)[1]),
                 ('blocked', variant(False, {12}, {12}, False)[1])]
    for name, host in relatives:
        data = re.search(rf'def {name}Rows : List Nat :=\s*\[([^\]]+)\]', source)
        assert data and tuple(map(int, re.findall(r'\d+', data[1]))) == tuple(map(mask, host))
    full_data = re.search(r'def copyDeep[^\n]*table \[([^\]]+)\]', source)
    assert full_data and embedding(case(False)[0], relatives[0][1],
                                   list(map(int, re.findall(r'\d+', full_data[1]))))
    print('All three Lean adjacency tables and the full witness agree with the Python construction.')


if __name__ == '__main__':
    census()
    named_cases()
    deep_obstruction()
    check_lean_tables()
