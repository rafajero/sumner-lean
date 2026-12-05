"""Independent finite checks for the rank factorization and the order-13 instance."""
from itertools import combinations, permutations
from pathlib import Path
import re


def matching(rows):
    owner = {}

    def extend(i, visited):
        for v in sorted(rows[i] - visited):
            visited.add(v)
            if v not in owner or extend(owner[v], visited):
                owner[v] = i
                return True
        return False

    for i in range(len(rows)):
        extend(i, set())
    return len(owner)


def hall_rank(rows):
    # Maximum matching size = |L| minus the greatest deficiency over all leaf subsets.
    n = len(rows)
    return min(n - len(S) + len(set().union(*(rows[i] for i in S)))
               for k in range(n + 1) for S in combinations(range(n), k))


def small_boards():
    checks = 0
    for mask in range(512):
        rows = [{j for j in range(3) if mask & (1 << (3 * i + j))} for i in range(3)]
        old = matching(rows)
        assert old == hall_rank(rows)
        safe = {z for z in range(3) if matching([r - {z} for r in rows]) == old}
        for pattern in range(8):
            new = [r | ({3} if pattern & (1 << i) else set()) for i, r in enumerate(rows)]
            useful = matching(new) > old
            for z in range(3):
                after = [r - {z} for r in new]
                assert (matching(after) > old) == (useful and z in safe)
                assert matching(after) == hall_rank(after)
                checks += 1
    return checks


N = 24
CORE = tuple(range(6))
PARENTS = (0, 0, 0, 2, 5, 5, 5)
FORWARD = (True, True, False, False, True, True, False)
INNER = ((1, 0), (2, 1), (2, 3), (3, 4), (4, 5))
ARCS = INNER + tuple((p, i) if FORWARD[i-6] else (i, p) for i, p in enumerate(PARENTS, 6))


def build_host():
    def forward(i, j):
        if i == 0:
            return j in (4, 6, 7)
        if j == 2:
            return False
        if i == 2:
            return j == 3
        if i == 1 and j == 4:
            return False
        if j >= 6 and i in (1, 3, 5):
            return i == 1 or (i == 5 and j <= 8)
        return j - i <= 12

    host = [set() for _ in range(N)]
    for i, j in combinations(range(N), 2):
        a, b = (i, j) if forward(i, j) else (j, i)
        host[a].add(b)
    return host


def check_tree_host(host):
    tree = [set() for _ in range(13)]
    for i, j in ARCS:
        tree[i].add(j)

    def component(start, allowed, adj):
        seen = {start}
        frontier = [start]
        while frontier:
            for v in (adj[frontier.pop()] & allowed) - seen:
                seen.add(v)
                frontier.append(v)
        return seen

    nodes = set(range(13))
    reverse = [{v for v in nodes if u in tree[v]} for u in nodes]
    undir = [a | b for a, b in zip(tree, reverse)]
    assert len(ARCS) == 12 and component(0, nodes, undir) == nodes
    assert {v for v in nodes if len(undir[v]) == 1} == nodes - set(CORE)
    assert 10 <= len(nodes) and 4 < 7 and 13 + 4 <= 3 * 7 and 5 <= 13 - 7
    connected = admissible = 0
    for four in combinations(nodes, 4):
        core = set(four)
        if component(four[0], core, undir) != core:
            continue
        connected += 1
        left = nodes - core
        while left:
            comp = component(min(left), left, undir)
            if not (all(len(tree[i]) == 1 for i in comp) or all(len(reverse[i]) == 1 for i in comp)):
                break
            left -= comp
        else:
            admissible += 1
    assert admissible == 0
    vs = set(range(N))
    back = [{i for i in vs if j in host[i]} for j in vs]
    assert all((j in host[i]) != (i in host[j]) for i, j in combinations(vs, 2))
    assert all(i not in host[i] for i in vs)
    for e in [None, *range(N)]:
        live = vs - {e}
        root = min(live)
        assert component(root, live, host) == component(root, live, back) == live
    assert len(host[0]) not in (11, 12)
    formal = Path(__file__).with_name('Sumner_ForcedCycle13.lean').read_text()
    for name, adj in [('treeRows', tree), ('hostRows', host)]:
        raw = re.search(r'def ' + name + r' : List ℕ := \[([^\]]+)\]', formal).group(1)
        assert [int(k) for k in raw.split(',')] == [sum(1 << j for j in row) for row in adj]
    return connected


def instance():
    host = build_host()
    connected = check_tree_host(host)
    outside = set(range(6, N))
    all_sites = set(range(N))
    def pools(available):
        return [{v for v in available if (v in host[p] if out else p in host[v])}
                for p, out in zip(PARENTS, FORWARD)]

    old = matching(pools(outside))
    useful = {x for x in CORE if matching(pools(outside | {x})) > old}
    safe = {z for z in outside if matching(pools(outside - {z})) == old}
    assert old == 6 and useful == {0, 2, 4} and safe == set(range(9, N))
    by_leaf = pools(outside)
    deficient = [S for k in range(8) for S in combinations(range(7), k)
                 if len(set().union(*(by_leaf[i] for i in S))) < k]
    assert deficient == [(0, 1, 4, 5)] and {PARENTS[i] for i in deficient[0]} == {0, 5}
    assert useful - set(PARENTS) == {4}
    for x in CORE:
        for z in outside:
            after = pools((outside - {z}) | {x})
            assert matching(after) == hall_rank(after)
            assert (matching(after) > old) == (x in useful and z in safe)

    # Every injection fixing 0,2,5, including targets that change several occupied sites.
    space = sorted(all_sites - {0, 2, 5})
    total = legal = one = 0
    complete = []
    for c, b, a in permutations(space, 3):
        total += 1
        g = (0, c, 2, b, a, 5)
        if not all(g[v] in host[g[u]] for u, v in INNER):
            continue
        legal += 1
        one += len(set(g) - set(CORE)) == 1
        if matching(pools(all_sites - set(g))) == 7:
            complete.append(g)
    assert total == 7980
    assert set(complete) == {(0, 3, 2, 1, z, 5) for z in range(9, N)}

    # Separate enumeration of every simple open chain, any start, order, length or exit.
    tested = legal_chains = simple_gains = 0
    for k in (1, 2, 3):
        for route in permutations((1, 3, 4), k):
            for z in outside:
                tested += 1
                g = list(CORE)
                for u, v in zip(route, (*route[1:], z)):
                    g[u] = v
                if not all(g[v] in host[g[u]] for u, v in INNER):
                    continue
                legal_chains += 1
                simple_gains += matching(pools(all_sites - set(g))) == 7
    assert tested == 270 and simple_gains == 0
    return (f'Initial rank {old}/7; sole deficient set {deficient[0]} (parents 0 and 5); useful origins {sorted(useful)}, movable 4; dispensable exits 9..23. '
            f'All {total} fixed-parent core maps: {legal} legal, {one} legal one-site, '
            f'{len(complete)} complete, all swapping 1 and 3. '
            f'All {tested} simple chains: {legal_chains} legal, {simple_gains} complete. '
            f'H3: {connected} connected four-sets, none admissible; all 24 vertex deletions strongly connected.')


if __name__ == '__main__':
    print(f'{small_boards()} exchanges checked on all 512 labelled 3-by-3 boards.')
    print(instance())
