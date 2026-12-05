"""Exhaust the specified neighbourhoods of the established 17-vertex tree."""
from ast import literal_eval
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '81'))
import verify_pair as prev

FOUR = (0, 1, 5, 6)
PARENTS = set(prev.PARENTS)
BASE = set(prev.CORE)


def new_host():
    host = prev.host()
    for site in prev.EXT:
        prev.orient(host, 4, site)
    prev.orient(host, 3, 12)
    source = (HERE / 'Sumner_ThreeMoveHost.lean').read_text()
    encoded = source.split('def hostRows : List ℕ := ', 1)[1].splitlines()[0]
    assert literal_eval(encoded) == [sum(1 << v for v in row) for row in host]
    prev.robust(host)
    return host


def legal(host, f):
    return all(f[j] in host[f[i]] for i, j in prev.INNER)


def layouts(host, support):
    """Exact support. Old positions of mobile vertices can be reused."""
    fixed = BASE - set(support)
    for targets in permutations(sorted(prev.SITES - fixed), len(support)):
        if any(i == v for i, v in zip(support, targets)):
            continue
        f = list(prev.CORE)
        for i, v in zip(support, targets):
            f[i] = v
        if legal(host, f):
            yield tuple(f)


def original_copy(host, f, leaves):
    assert leaves is not None
    copy = tuple(f) + tuple(leaves)
    assert len(set(copy)) == 17
    assert all(copy[j] in host[copy[i]] for i, j in prev.ARCS)
    return copy


def chain_test(old):
    f = (0, 2, 12, 3, 4, 5, 6, 7, 8)
    rows = prev.rows(old, f)
    residual = [row if i != 3 else set() for i, row in enumerate(rows)]
    rank, _, critical = prev.max_def(residual)
    assert legal(old, f) and rank == 7 and critical == {1, 9, 10, 11}
    assert rows[3] == {29, 30, 31} and rows[3].isdisjoint(critical)
    original_copy(old, f, prev.solve_leaves(rows))
    print('R81 chain: residual rank 7, critical columns 1,9,10,11; new leaf choices 29,30,31.')


def tie_tests():
    counts = []
    for name, host in [(n, prev.make(n)) for n in prev.NAMES] + [('R81', prev.host())]:
        best, oldset, _ = prev.max_def(prev.rows(host, prev.CORE))
        drops = 0
        for label in prev.CORE:
            for f in layouts(host, (label,)):
                m, group, _ = prev.max_def(prev.rows(host, f))
                drops += m == best and group.bit_count() < oldset.bit_count()
        counts.append(drops)
        print('Single moves preserving rank and reducing the canonical leaf set:', name, drops)
    assert counts == [21, 20, 42, 0, 0]


def census(host):
    rows_by_pair = {}
    modes = Counter()
    for pair in combinations(prev.CORE, 2):
        histogram = Counter()
        for f in layouts(host, pair):
            rows = prev.rows(host, f)
            rank = prev.matching(rows)
            histogram[rank] += 1
            if rank != 8:
                continue
            original_copy(host, f, prev.solve_leaves(rows))
            vacated = prev.C.intersection(BASE) - set(f)
            only_inside = prev.matching([s & prev.C if i in FOUR else s for i, s in enumerate(rows)]) == 8
            outside = any(prev.matching([s - prev.C if i == a else s for i, s in enumerate(rows)]) == 8 for a in FOUR)
            avoids_vacated = prev.matching([s - vacated if i in FOUR else s for i, s in enumerate(rows)]) == 8
            modes[pair, only_inside, outside, avoids_vacated] += 1
        rows_by_pair[pair] = histogram
    return rows_by_pair, modes


def profile(host, f, cache):
    parents = tuple(f[i] for i in sorted(PARENTS))
    key = (tuple(sorted(f)), parents)
    if key not in cache:
        rows = prev.rows(host, f)
        m, subset, _ = prev.max_def(rows)
        assert m == prev.matching(rows)
        cache[key] = m, subset.bit_count(), len(set().union(*(rows[i] for i in FOUR)))
    return cache[key]


def one_site(host):
    """Zero or one exchanged occupied site, arbitrary extra cycles. End parents
    are fixed, and at most one of the two parents with a single leaf can move."""
    counts = Counter()
    cache = {}
    for active, other in ((2, 6), (6, 2)):
        mobile = sorted(BASE - {0, 8, other})
        exchanges = [(None, None), *product(mobile, sorted(prev.SITES - BASE))]
        for x, z in exchanges:
            sites = set(mobile) if x is None else (set(mobile) - {x}) | {z}
            for targets in permutations(sorted(sites)):
                f = list(prev.CORE)
                for label, target in zip(mobile, targets):
                    f[label] = target
                # Maps with both parents fixed were already counted in the first branch.
                if active == 6 and f[6] == 6:
                    continue
                if legal(host, f):
                    counts[(int(x is not None), *profile(host, f, cache))] += 1
    assert sum(counts.values()) == 1013
    assert sum(n for (d, *_), n in counts.items() if d == 0) == 9
    assert all(rank <= 7 and (rank < 7 or size >= 4) for (_, rank, size, _) in counts)
    print('Zero/one exchanged site, two end parents fixed, at most one single-leaf parent moved:',
          sorted(counts.items()))


def fixed_parents(host):
    mobile = (1, 3, 4, 5, 7)
    domains = [
        [v for v in sorted(prev.SITES - PARENTS)
         if all(v in host[a] for a, b in prev.INNER if b == i and a in PARENTS)
         and all(b in host[v] for a, b in prev.INNER if a == i and b in PARENTS)]
        for i in mobile
    ]
    ranks = Counter()
    for targets in product(*domains):
        if len(set(targets)) != len(mobile):
            continue
        f = list(prev.CORE)
        for i, target in zip(mobile, targets):
            f[i] = target
        if legal(host, f):
            ranks[prev.matching(prev.rows(host, f))] += 1
    assert ranks == {6: 32, 7: 42}
    print('All four leaf parents fixed, unrestricted other core images:', sorted(ranks.items()))


def one_site_four(host):
    """Exclude distance exactly four with one vacated site, without pinning parents."""
    checked = 0
    for support in combinations(prev.CORE, 4):
        for released, final in product(support, sorted(prev.SITES - BASE)):
            target_set = (set(support) - {released}) | {final}
            for targets in permutations(sorted(target_set)):
                if any(i == v for i, v in zip(support, targets)):
                    continue
                f = list(prev.CORE)
                for i, v in zip(support, targets):
                    f[i] = v
                if legal(host, f):
                    checked += 1
                    assert prev.matching(prev.rows(host, f)) < 8
    witness = (12, 3, 2, 0, 5, 1, 6, 7, 8, 15, 9, 29, 14, 13, 11, 10, 4)
    original_copy(host, witness[:9], witness[9:])
    assert BASE - set(witness[:9]) == {4} and set(witness[:9]) - BASE == {12}
    assert sum(i != witness[i] for i in prev.CORE) == 5
    print('One exchanged site, arbitrary parents: no winners at distance four among', checked,
          'legal placements; explicit winner at distance five.')


def run():
    old, new = prev.host(), new_host()
    chain_test(old)
    tie_tests()
    rows, modes = census(old)
    assert len(rows) == 36 and sum(sum(h.values()) for h in rows.values()) == 507
    winners = {p: h[8] for p, h in rows.items() if h[8]}
    assert winners == {(1, 2): 17, (2, 3): 148, (5, 6): 148}
    assert modes == {((1, 2), True, False, False): 17, ((2, 3), False, True, True): 148,
                     ((5, 6), False, True, True): 148}
    print('R81 all 36 pairs, (legal, full):', [(p, sum(h.values()), h[8]) for p, h in rows.items()])
    print('R81 complete placements by support:', winners)
    assert profile(new, prev.CORE, {}) == (7, 4, 3)
    for k, expected in ((1, 27), (2, 177)):
        counts = Counter()
        cache = {}
        for s in combinations(prev.CORE, k):
            for f in layouts(new, s):
                counts[profile(new, f, cache)[:2]] += 1
        assert sum(counts.values()) == expected and all(r <= 7 and size == 4 for r, size in counts)
        print('R82 exact support', k, 'rank and largest-set size:', sorted(counts.items()))
    triples = Counter()
    for s in combinations(prev.CORE, 3):
        for f in layouts(new, s):
            rows = prev.rows(new, f)
            if prev.matching(rows) == 8:
                original_copy(new, f, prev.solve_leaves(rows))
                triples[s, len(BASE - set(f))] += 1
    assert triples == {((2, 3, 4), 2): 190, ((2, 3, 4), 3): 1324,
                       ((4, 5, 6), 2): 190, ((4, 5, 6), 3): 1324}
    print('R82 winning triples by support and vacated-site count:', sorted(triples.items()))
    one_site(new)
    fixed_parents(new)
    one_site_four(new)


if __name__ == '__main__':
    run()
