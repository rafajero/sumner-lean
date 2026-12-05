"""Independently reconcile the source trees, Lean edge lists and pointwise costs."""
import ast
import csv
import re
from collections import defaultdict
from pathlib import Path

from check_maps import check as check_transports

HERE = Path(__file__).resolve().parent


def rows(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))


def source_sites(trees):
    for identifier, arcs in trees.items():
        neighbours = [set() for _ in range(16)]
        for u, v in arcs:
            neighbours[u].add(v)
            neighbours[v].add(u)
        assert len(arcs) == 15
        for p, around in enumerate(neighbours):
            if len(around) != 4:
                continue
            for outgoing in (0, 1):
                leaves = {x for x in around if int((p, x) in arcs) != outgoing}
                branch = around - leaves
                if len(leaves) != 3 or any(len(neighbours[x]) != 1 for x in leaves):
                    continue
                pending, seen = list(branch), {p}
                while pending:
                    x = pending.pop()
                    if x not in seen:
                        seen.add(x)
                        pending.extend(neighbours[x] - seen)
                if len(seen) == 13:
                    yield identifier, p, outgoing


def key(row):
    return row['mat_id'], int(row['pivot']), int(row['outgoing'])


def branch_counts(trees, sites):
    unmarked, marked = set(), set()
    for identifier, pivot, outward in sites:
        arcs = trees[identifier]
        adjacency = {v: set() for v in range(16)}
        for u, v in arcs:
            adjacency[u].add(v)
            adjacency[v].add(u)
        root, = [v for v in adjacency[pivot] if int((pivot, v) in arcs) == outward]
        pending, branch = [root], set()
        while pending:
            v = pending.pop()
            if v not in branch:
                branch.add(v)
                pending.extend(adjacency[v] - {pivot} - branch)
        assert len(branch) == 12

        def form(v, parent, flip):
            return tuple(sorted((int(((v, w) in arcs) != flip), form(w, v, flip))
                                for w in adjacency[v] & branch if w != parent))

        marked.add(min(form(root, pivot, flip) for flip in (False, True)))
        unmarked.add(min(form(v, pivot, flip) for v in branch for flip in (False, True)))
    return len(unmarked), len(marked)


def read_lean():
    graphs, records, costs, cores = {}, {}, {}, {}
    for path in HERE.glob('Sumner_SingleLayer*.lean'):
        for block in path.read_text().split('\n\n'):
            graph = re.fullmatch(r'def (\w+) : Edges 16 := (\[[^\n]*\])', block)
            site = re.match(r'noncomputable def s(\d+) : SingleCatalog.Site :=\n  ⟨"([^"]+)",(\w+),(\d+),(true|false),s\d+cost,(\d+),', block)
            cost = re.match(r'def s(\d+)cost ', block)
            core = re.match(r'def s(\d+)coreCost ', block)
            if graph:
                graphs[graph[1]] = set(ast.literal_eval(graph[2]))
            if site:
                i, identifier, graph_name, pivot, outward, cap = site.groups()
                records[int(i)] = (identifier, int(pivot), int(outward == 'true')), graph_name, int(cap)
            if cost:
                cases = {(int(r), int(t)): int(e) for r, t, e in re.findall(r'if r=(\d+) ∧ t=(\d+) then (\d+) else', block)}
                default = re.search(r'max \(s(\d+)coreCost t\) \((\d+)-\(r\+2\*t\)\)$', block)
                assert default and default[1] == cost[1]
                costs[int(cost[1])] = cases, int(default[2])
            if core:
                assert block.endswith((':= 0', '| _ => 0'))
                cores[int(core[1])] = {int(t): int(e) for t, e in re.findall(r'\| (\d+) => (\d+)', block)}
    assert len(records) == len(costs) == len(cores) == 121
    return graphs, records, costs, cores


def check():
    source = rows(HERE.parent / '61' / 'adaptive_outside.csv')
    trees = {row['id']: {tuple(map(int, arc.split('>'))) for arc in row['arcs'].split(',')} for row in source}
    sites = rows(HERE / 'sites.csv')
    points = rows(HERE / 'points.csv')
    expected = list(source_sites(trees))
    assert [key(row) for row in sites] == expected
    assert len(expected) == 121 and len({s[0] for s in expected}) == 95
    old = rows(HERE.parent / '61' / 'family_bounds.csv')
    assert {s[0] for s in expected}.isdisjoint(row['mat_id'] for row in old)
    assert branch_counts(trees, expected) == (98, 102)
    graphs, records, costs, cores = read_lean()
    by_site = defaultdict(dict)
    for row in points:
        coordinate = int(row['r']), int(row['t'])
        assert coordinate not in by_site[key(row)]
        by_site[key(row)][coordinate] = int(row['extra'])
    strong, ordinary, strips, exceptions = set(), set(), [], []
    for i, row in enumerate(sites):
        site, graph_name, lean_cap = records[i]
        assert site == key(row) and graphs[graph_name] == trees[site[0]]
        explicit, gap = costs[i]
        assert gap == int(row['gap']) == int(row['B']) - 15
        short = list(map(int, row['pruned_extras'].split()))
        assert len(short) == int(row['B']) - 12
        assert cores[i] == {t: e for t, e in enumerate(short) if e}
        coordinates = by_site[site]
        assert set(coordinates) == {(r, t) for t in range((gap+1)//2) for r in range(gap-2*t)}
        assert explicit.keys() <= coordinates.keys()
        for (r, t), e in coordinates.items():
            assert e == explicit.get((r, t), max(cores[i].get(t, 0), gap-r-2*t, 0))
            if e:
                exceptions.append((i, r, t, e))
        cap = max([0, *short, *coordinates.values()])
        assert cap == int(row['uniform_extra']) == lean_cap
        if cap <= 1:
            ordinary.add(site)
        if cap == 0:
            strong.add(site)
        strips.extend((site, t, e) for t, e in cores[i].items())
    assert len(ordinary) == 121 and len(strong) == 70
    assert len({s[0] for s in strong}) == 58
    assert len(points) == 1299 and len(exceptions) == 108
    assert strips == [(('c16-028354051', 8, 0), 6, 1)]
    print('Mat IDs / labelled sites: 95 / 121')
    print('All 95 identifiers lie outside the round-61 growth catalogue.')
    print('Original 15 arrows, pivot and side verified for each site.')
    print('Distinct branch shapes up to global reversal: 98 unmarked, 102 rooted.')
    print('Ordinary families:', len(ordinary), 'strong families:', len(strong))
    print('Distinct Mat IDs with at least one strong family:', len({s[0] for s in strong}))
    print('Finite points in degree exceptions:', len(points), 'still needing the extra vertex in the certificate:', len(exceptions))
    print('Pruned indices still costing one for the uniform stronger claim:', len(strips))
    print('Maximum uniform additive cost:', max(int(row['uniform_extra']) for row in sites))
    print('Every reported exception and cost reconciled against the Lean definitions.')
    assert check_transports() == {'corner': 1255, 'pruned': 1016}


if __name__ == '__main__':
    check()
