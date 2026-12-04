"""Reproduce the independent and shared-parent tests on every oriented tree of orders 2–10."""
import argparse
import csv
from collections import Counter, defaultdict
from functools import lru_cache
from io import StringIO
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '30'))
from classify import adjacency, classify, code, next_order

# Number of unrooted, unlabeled oriented trees, OEIS A000238.
ORDERS = (0, 1, 1, 3, 8, 27, 91, 350, 1376, 5743, 24635)


def ordered_reserve(entries):
    """Entries are (order, terminal count minus one) as in SignedTree.reserve."""
    later = reserve = 0
    for size, demand in reversed(entries):
        reserve = max(reserve, demand - later)
        later += size
    return reserve


@lru_cache(maxsize=None)
def exhaustive_min(entries):
    """Minimize over each possible first component, independently of sorting."""
    if not entries:
        return 0
    total = sum(size for size, _ in entries)
    return min(max(0, demand - (total - size),
                   exhaustive_min(entries[:i] + entries[i + 1:]))
               for i, (size, demand) in enumerate(entries))


@lru_cache(maxsize=None)
def minimum_reserve(entries):
    ordered = sorted(entries, key=lambda entry: entry[1], reverse=True)
    optimum = ordered_reserve(ordered)
    bound = max((d - sum(n for n, e in entries if e < d) for _, d in entries), default=0)
    assert optimum == max(0, bound) == exhaustive_min(entries)
    return optimum


def rooted_pools(graph, root, dual):
    """Delete forward arcs, then group all resulting nonroot components by father of head."""
    if any(sign == dual for _, sign in graph[root]):
        return None
    n = len(graph)
    parent = [-1] * n
    head = [-1] * n
    sizes = Counter()
    leaves = Counter()
    children = defaultdict(list)
    queue = [root]
    head[root] = root
    for x in queue:
        sizes[head[x]] += 1
        inward = 0
        for y, sign in graph[x]:
            if y == parent[x]:
                continue
            parent[y] = x
            queue.append(y)
            if sign != dual:
                head[y] = y
                children[x].append(y)
            else:
                head[y] = head[x]
                inward += 1
        if inward == 0:
            leaves[head[x]] += 1
    assert len(queue) == n and sizes[root] == leaves[root] == 1
    independent = sum(leaves[h] - 1 for h in sizes)
    shared = sum(minimum_reserve(tuple(sorted((sizes[h], leaves[h] - 1) for h in heads)))
                 for heads in children.values())
    assert 0 <= shared <= independent
    return independent, shared, len(children)


def csv_text(header, rows):
    buf = StringIO()
    out = csv.writer(buf, lineterminator='\n')
    out.writerow(header)
    out.writerows(rows)
    return buf.getvalue()


def arc_text(edges):
    return ' '.join(f'{u}>{v}' for u, v in edges)


def caterpillar_profile(graph):
    """Known structural families, evaluated only on misses of the shared-parent test."""
    core = {v for v, neighbors in enumerate(graph) if len(neighbors) >= 2}
    internal = {v: [sign for w, sign in graph[v] if w in core] for v in core}
    caterpillar = all(len(signs) <= 2 for signs in internal.values())
    directed_spine = caterpillar and all(signs.count(True) <= 1 and signs.count(False) <= 1
                                        for signs in internal.values())
    diameter = 0
    for start in range(len(graph)):
        distance = {start: 0}
        queue = [start]
        for v in queue:
            for w, _ in graph[v]:
                if w not in distance:
                    distance[w] = distance[v] + 1
                    queue.append(w)
        diameter = max(diameter, max(distance.values()))
    if caterpillar:
        assert diameter == len(core) + 1
    known = caterpillar and (diameter <= 4 or directed_spine)
    return len(core), diameter, int(caterpillar), int(directed_spine), int(known)


def run():
    trees = [()]
    summary, old_nine, outside = [], [], []
    first = []
    totals = Counter()
    for n in range(2, 11):
        trees = next_order(trees, n)
        assert len(trees) == ORDERS[n]
        counts = Counter()
        for edges in trees:
            graph = adjacency(n, edges)
            # Round 30 finds the roots again, checks backward degrees against
            # terminal counts, and tests paths by an independent degree test.
            previous, old_rows = classify(n, edges)
            old = {(r, dual): (charge, support) for r, dual, charge, support in old_rows}
            candidates = {}
            for dual in (False, True):
                for r in range(n):
                    stats = rooted_pools(graph, r, dual)
                    if stats is not None:
                        candidates[r, dual] = stats
            counts['tested'] += 2*n
            counts['source'] += len(candidates)
            assert candidates and {k: (v[0], v[2]) for k, v in candidates.items()} == old
            old_ok = any(2*b+1 <= s for b, _, s in candidates.values())
            shared_ok = any(2*d+1 <= s for _, d, s in candidates.values())
            assert old_ok == (previous != 'outside') and (not old_ok or shared_ok)
            counts['old'] += old_ok
            counts['new'] += shared_ok and not old_ok
            counts['covered'] += shared_ok
            counts['outside'] += not shared_ok
            if not old_ok and (n <= 9 or not shared_ok):
                best_old = min(2*(n+b)-s-1 for b, _, s in candidates.values())
                best = min(2*(n+d)-s-1 for _, d, s in candidates.values())
                key = min(code(graph, x) for x in range(n))
                roots = ' '.join(f'{r}{"R" if dual else "F"}:{d}/{s}'
                                 for (r, dual), (_, d, s) in sorted(candidates.items())
                                 if 2*(n+d)-s-1 == best)
                row = (n, key, arc_text(edges), 2*n-2, best_old, best, roots)
                if n <= 9:
                    old_nine.append((*row, 'recovered' if shared_ok else 'outside'))
                if not shared_ok:
                    outside.append((*row, *caterpillar_profile(graph)))
                    if not first or n == first[0][0]:
                        first.append(row)
        assert counts['old'] + counts['new'] + counts['outside'] == ORDERS[n]
        summary.append((n, ORDERS[n], *(counts[k] for k in
                       ('old', 'new', 'covered', 'outside', 'tested', 'source'))))
        totals.update(counts)
        print(f'n={n}: {ORDERS[n]} classes, {counts["old"]} independent, '
              f'{counts["new"]} recovered, {counts["outside"]} outside.', flush=True)
    assert len(old_nine) == 46 and sum(ORDERS[2:10]) == 7599
    print(f'{sum(ORDERS[2:])} classes, {totals["tested"]} choices of root/orientation, '
          f'{totals["source"]} source choices.', flush=True)
    print(f'First residual order {first[0][0]}; {len(first)} classes at that order.')
    for n, _, arcs, target, _, best, roots in first:
        print(f'  n={n} arcs {arcs}; target {target}; best {best}; witness(es) {roots}')
    known_count = sum(row[-1] for row in outside)
    print(f'{known_count} of {len(outside)} misses meet the diameter-4 or directed-spine '
          f'caterpillar theorem. The other {len(outside)-known_count} have orders '
          f'{sorted({row[0] for row in outside if not row[-1]})}.')
    headers = ('n', 'canonical_code', 'arcs', 'sumner', 'best_independent_order',
               'best_shared_order', 'minimizers_root_direction:reserve/supports')
    return {
        'census.csv': csv_text(('n', 'classes', 'independent', 'newly_covered', 'covered',
                               'outside', 'root_orientation_choices', 'source_choices'), summary),
        'previous_46.csv': csv_text((*headers, 'shared_result'), sorted(old_nine)),
        'remaining.csv': csv_text((*headers, 'nonleaves', 'diameter', 'caterpillar',
                                  'directed_spine', 'reid_wormald_test'), sorted(outside)),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true', help='write the three CSV tables')
    mode.add_argument('--check', action='store_true', help='recompute and compare each published table')
    args = parser.parse_args()
    for filename, output in run().items():
        path = HERE / filename
        if args.write:
            path.write_text(output)
        elif path.read_text() != output:
            raise ValueError(f'Census differs from {filename}')
    if args.check:
        print('All three published tables reproduced exactly.')
