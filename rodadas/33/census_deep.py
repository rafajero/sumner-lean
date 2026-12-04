"""Shared-parent test at orders 11 and 12, restricted to at least seven nonleaves."""
import argparse
from collections import Counter, defaultdict
from importlib.util import module_from_spec, spec_from_file_location
from math import comb, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '30'))
spec = spec_from_file_location('sumner_census32', HERE.parent / '32' / 'census.py')
base = module_from_spec(spec)
spec.loader.exec_module(base)

UNDIRECTED = (0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551)
DIRECTED = (0, 1, 1, 3, 8, 27, 91, 350, 1376, 5743, 24635, 108968, 492180)


def underlying(n, edges):
    neighbors = [[] for _ in range(n)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    return neighbors


def centers(graph):
    left = set(range(len(graph)))
    degree = list(map(len, graph))
    leaves = [v for v in left if degree[v] <= 1]
    while len(left) > 2:
        left.difference_update(leaves)
        next_leaves = []
        for v in leaves:
            for w in graph[v]:
                degree[w] -= 1
                if w in left and degree[w] == 1:
                    next_leaves.append(w)
        leaves = next_leaves
    return sorted(left)


def shape_code(graph, root, parent=-1):
    return '(' + ''.join(sorted(shape_code(graph, v, root) for v in graph[root] if v != parent)) + ')'


def next_shapes(old, n):
    found = {}
    for tree in old:
        for u in range(n-1):
            edges = tree + ((u, n-1),)
            graph = underlying(n, edges)
            key = min(shape_code(graph, r) for r in centers(graph))
            found.setdefault(key, edges)
    assert len(found) == UNDIRECTED[n]
    return found.values()


def rooted_count(graph, root, parent):
    # Each child branch has 2*m possible directed types, with repetition among
    # isomorphic branches. This count is independent of the orientation masks.
    counts = Counter(rooted_count(graph, v, root) for v in graph[root] if v != parent)
    signature = '(' + ''.join(sorted(key*k for (key, _), k in counts.items())) + ')'
    number = prod(comb(2*m + k - 1, k) for (_, m), k in counts.items())
    return signature, number


def oriented_count(graph, middle):
    if len(middle) == 1:
        return rooted_count(graph, middle[0], -1)[1]
    left, right = middle
    code_l, m = rooted_count(graph, left, right)
    code_r, k = rooted_count(graph, right, left)
    return m*k*(1 if code_l == code_r else 2)


def root_choices(n, graph):
    rows = {}
    for reverse in (False, True):
        for root in range(n):
            stats = base.rooted_pools(graph, root, reverse)
            if stats is not None:
                rows[root, reverse] = stats
    assert rows
    return rows


def margins(rows):
    previous = max(s - 2*b - 1 for b, _, s in rows.values())
    shared = max(s - 2*d - 1 for _, d, s in rows.values())
    assert previous <= shared
    return previous, shared


def certificates(n, edges, rows, best):
    # Independently recover the sources and local charges by undirected component
    # traversal and recursive minimization, for every boundary witness published.
    graph = base.adjacency(n, edges)
    again = {}
    for dual in (False, True):
        for r in range(n):
            if any(sign == dual for _, sign in graph[r]):
                continue
            parent = {r: -1}
            queue = [r]
            backs = [[] for _ in graph]
            groups = defaultdict(list)
            for x in queue:
                for y, sign in graph[x]:
                    if y in parent:
                        continue
                    parent[y] = x
                    queue.append(y)
                    if sign == dual:
                        backs[x].append(y)
                    else:
                        groups[x].append(y)
            def walk(h):
                nodes = [h]
                for v in nodes:
                    nodes.extend(backs[v])
                return len(nodes), sum(not backs[v] for v in nodes)-1
            parts = [[walk(h) for h in heads] for heads in groups.values()]
            free = sum(base.exhaustive_min(tuple(sorted(group))) for group in parts)
            again[r, dual] = sum(d for group in parts for _, d in group), free, len(groups)
    assert again == rows and margins(again)[1] == best
    return ' '.join(f'{r}{"R" if dual else "F"}:{d}/{s}' for (r, dual), (_, d, s)
                    in sorted(rows.items()) if s-2*d-1 == best)


def run():
    shapes = [()]
    summary, witnesses = [], []
    for n in range(2, 13):
        shapes = next_shapes(shapes, n)
        if n < 11:
            continue
        all_types = 0
        by_core = defaultdict(Counter)
        lowest = {}
        first = {}
        misses = []
        for edges in shapes:
            graph = underlying(n, edges)
            mid = centers(graph)
            expected = oriented_count(graph, mid)
            all_types += expected
            core = sum(len(neighbors) > 1 for neighbors in graph)
            if core < 7:
                continue
            data = by_core[core]
            data['shapes'] += 1
            seen = set()
            for mask in range(1 << (n-1)):
                arcs = tuple((v, u) if mask & (1 << i) else (u, v)
                             for i, (u, v) in enumerate(edges))
                adj = base.adjacency(n, arcs)
                code = min(base.code(adj, r) for r in mid)
                if code in seen:
                    continue
                seen.add(code)
                rows = root_choices(n, adj)
                previous, best = margins(rows)
                data['classes'] += 1
                data['sources'] += len(rows)
                data['path'] += any(b == 0 for b, _, _ in rows.values())
                data['independent'] += previous >= 0
                data['gain'] += previous < 0 <= best
                data['outside'] += best < 0
                if core not in lowest or best < lowest[core]:
                    lowest[core] = best
                    data['at_minimum'] = 0
                    first[core] = arcs, rows
                if best == lowest[core]:
                    data['at_minimum'] += 1
                if best < 0:
                    misses.append((core, best, arcs, rows))
            assert len(seen) == expected, (n, edges, len(seen), expected)
        assert all_types == DIRECTED[n]
        for core, data in sorted(by_core.items()):
            assert data['path'] <= data['independent']
            assert data['classes'] == data['independent'] + data['gain'] + data['outside']
            summary.append((n, core, *(data[k] for k in ('shapes','classes','path','independent','gain','outside')),
                            lowest[core], data['at_minimum'], 2*n*data['classes'], data['sources']))
            if lowest[core] >= 0:
                arcs, rows = first[core]
                witnesses.append((n, core, 'smallest margin', lowest[core], base.arc_text(arcs),
                                  certificates(n, arcs, rows, lowest[core])))
        for core, best, arcs, rows in misses:
            witnesses.append((n, core, 'outside', best, base.arc_text(arcs), certificates(n, arcs, rows, best)))
        total = sum(c['classes'] for c in by_core.values())
        failed = sum(c['outside'] for c in by_core.values())
        print(f'n={n}, {len(shapes)} underlying shapes, {all_types} oriented classes overall, '
              f'{total} with at least seven nonleaves, {failed} outside.', flush=True)
    return {
        'deep_census.csv': base.csv_text(('n','nonleaves','underlying_shapes','classes','paths','independent',
                                         'shared_gain','outside','minimum_best_margin','classes_at_minimum',
                                         'roots_with_both_directions','source_choices'), summary),
        'deep_witnesses.csv': base.csv_text(('n','nonleaves','kind','best_margin','arcs',
                                             'maximizers_root_direction:reserve/supports'), sorted(witnesses))
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name, content in run().items():
        p = HERE / name
        if args.write:
            p.write_text(content)
        elif p.read_text() != content:
            raise ValueError(name)
    if args.check:
        print('Targeted census and all published witnesses reproduced.')
