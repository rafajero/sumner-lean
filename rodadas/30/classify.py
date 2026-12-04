"""Enumerate oriented trees up to isomorphism, retaining reversal as a test choice."""
from collections import Counter
from itertools import permutations


def adjacency(n, edges):
    graph = [[] for _ in range(n)]
    for a, b in edges:
        graph[a].append((b, True))
        graph[b].append((a, False))
    return graph


def code(graph, root, parent=-1):
    branches = sorted((sign, code(graph, y, root))
                      for y, sign in graph[root] if y != parent)
    return '(' + ''.join(('>' if sign else '<') + child for sign, child in branches) + ')'


def next_order(old, n):
    trees = {}
    for edges in old:
        for v in range(n - 1):
            for arc in [(v, n - 1), (n - 1, v)]:
                candidate = edges + (arc,)
                graph = adjacency(n, candidate)
                key = min(code(graph, x) for x in range(n))
                trees.setdefault(key, candidate)
    return trees.values()


def rooted(n, edges, root):
    """Parent test, dummy count, and number of distinct tails of forward arcs."""
    graph = adjacency(n, edges)
    if any(not forward for _, forward in graph[root]):
        return None
    active = set()
    backs = [[] for _ in range(n)]
    order = [root]
    parent = {root: root}
    for x in order:
        for y, forward in graph[x]:
            if y == parent[x]:
                continue
            parent[y] = x
            order.append(y)
            if forward:
                active.add(x)
            else:
                backs[x].append(y)
    b = sum(max(0, len(children) - 1) for children in backs)

    # Independent component traversal: remove all forward edges, recover each
    # in-arborescence, and count its terminals and actual flattened children.
    assigned = set()
    centers = set()
    slots = 0
    for h in order:
        if h in assigned:
            continue
        part = [h]
        for v in part:
            part.extend(backs[v])
        assigned.update(part)
        slots += sum(not backs[v] for v in part) - 1
        if h != root:
            centers.add(parent[h])
    assert len(assigned) == n and slots == b and centers == active
    return b, len(active)


def degree_test(n, edges):
    """Independent path test: for a source root, incoming children at x are
    indegree(x) minus one precisely when the parent lies in its in-neighborhood."""
    graph = adjacency(n, edges)
    witnesses = []
    for r in range(n):
        for reverse in (False, True):
            incoming = [{w for w, sign in neighbors if sign == reverse} for neighbors in graph]
            if incoming[r]:
                continue
            parents = {r: None}
            todo = [r]
            for v in todo:
                for w, _ in graph[v]:
                    if w not in parents:
                        parents[w] = v
                        todo.append(w)
            counts = [len(incoming[v] - {parents[v]}) for v in range(n)]
            if max(counts) <= 1:
                witnesses.append((r, reverse))
    return set(witnesses)


def classify(n, edges):
    rows = []
    for rev in (False, True):
        oriented = tuple((v, u) for u, v in edges) if rev else edges
        for r in range(n):
            result = rooted(n, oriented, r)
            if result is not None:
                rows.append((r, rev, *result))
    paths = {(r, rev) for r, rev, b, _ in rows if b == 0}
    assert paths == degree_test(n, edges)
    if paths:
        return 'paths', rows
    if any(b == 1 and k >= 3 for _, _, b, k in rows):
        return 'one', rows
    if any(k >= 2*b + 1 for _, _, b, k in rows):
        return 'more', rows
    return 'outside', rows


def main():
    expected = [0, 1, 1, 3, 8, 27, 91, 350, 1376, 5743]  # OEIS A000238
    trees = [()]
    print('n,total,paths,one_additional,more_additional,outside')
    first = {}
    for n in range(1, 10):
        if n > 1:
            trees = next_order(trees, n)
        count = Counter()
        for edges in trees:
            group, rows = classify(n, edges)
            count[group] += 1
            if group != 'paths' and (group not in first or n == first[group][0]):
                if group not in first:
                    first[group] = (n, [])
                first[group][1].append((edges, rows))
        assert len(trees) == expected[n]
        print(n, len(trees), *(count[k] for k in ['paths', 'one', 'more', 'outside']), sep=',')
    smallest, = first['outside'][1]
    witness, data = smallest
    assert first['outside'][0] == 6 and len(data) == 6
    assert min(2 * (6 + b) - support - 1 for _, _, b, support in data) == 11
    assert set(witness) == {(0, 1), (0, 2), (0, 3), (4, 1), (5, 1)}
    copies = sum(all((f[b] - f[a]) % 7 in (1, 2, 4) for a, b in witness)
                 for f in permutations(range(7), 6))
    assert copies == 0
    print('Paley(7): 5,040 injections tested; 0 copies of the first exception.')
    for group, (n, cases) in first.items():
        print(f'First {group}: order {n}, {len(cases)} classes')
        for edges, rows in cases[:4]:
            print('  arcs', edges, 'candidates (root,dual,extra,forward tails)', rows)


if __name__ == '__main__':
    main()
