"""Two order-17 trees, three tournaments of order 32. Standard Python only."""
from itertools import combinations, permutations
from pathlib import Path
import re

N = 32
CORE = tuple(range(10))
PATH = [(0, 1), (2, 1), (2, 3), (4, 3), (4, 5),
        (6, 5), (6, 7), (8, 7), (8, 9)]
FIXED = set(CORE[2:])
PARENTS = (0, 0, 0, 1, 1, 9, 9)


def case(positive):
    """Start from a cyclic tournament, break antipodal ties by label, then overwrite arcs."""
    arcs = [(p, i) if positive or p != 1 else (i, p)
            for i, p in enumerate(PARENTS, 10)]
    edges = PATH + arcs
    host = [set() for _ in range(N)]

    def put(i, j):
        assert i != j
        host[j].discard(i)
        host[i].add(j)

    for i, j in combinations(range(N), 2):
        put(i, j) if j - i <= N // 2 else put(j, i)
    for i, j in PATH + [(9, 14), (9, 15)]:
        put(i, j)
    for v in range(10, N):
        put(0, v) if v in (10, 11, 12) else put(v, 0)
        if positive:
            put(1, v) if v in (11, 12, 13) else put(v, 1)
        elif v in (10, 11, 12):
            put(v, 1)
            put(v, 2)
        else:
            put(1, v)
            for p in (10, 11, 12):
                put(v, p)
    return edges, host


def component(start, allowed, neighbors):
    reached = {start}
    stack = [start]
    while stack:
        for y in (neighbors[stack.pop()] & allowed) - reached:
            reached.add(y)
            stack.append(y)
    return reached


def profile(edges, host):
    graph = [set() for _ in range(17)]
    indeg, outdeg = [0] * 17, [0] * 17
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
        indeg[v] += 1
        outdeg[u] += 1
    nodes = set(range(17))
    assert len(edges) == 16 and component(0, nodes, graph) == nodes
    assert {i for i in nodes if len(graph[i]) > 1} == set(CORE)
    # For a connected core of a tree, the official no-cross partition must be
    # constant on each outside component. Its two possible signs use degrees
    # in the original tree, including the unique attachment to the core.
    connected = admissible = 0
    for four in combinations(range(17), 4):
        core = set(four)
        if component(four[0], core, graph) != core:
            continue
        connected += 1
        unseen = nodes - core
        while unseen:
            group = component(min(unseen), unseen, graph)
            if not (all(indeg[i] == 1 for i in group) or all(outdeg[i] == 1 for i in group)):
                break
            unseen -= group
        else:
            admissible += 1
    assert admissible == 0
    assert all(i not in host[i] for i in range(N))
    assert all((j in host[i]) != (i in host[j]) for i, j in combinations(range(N), 2))
    vertices = set(range(N))
    reverse = [{i for i in vertices if j in host[i]} for j in range(N)]
    for excluded in [None, *range(N)]:
        alive = vertices - {excluded}
        root = min(alive)
        assert component(root, alive, host) == component(root, alive, reverse) == alive
    degrees = [len(row) for row in host]
    assert any(d not in (15, 16) for d in degrees)
    return connected, min(degrees), max(degrees)


def candidates(edges, host, core_map):
    outside = set(range(N)) - set(core_map)
    return [{z for z in outside if
             (z in host[core_map[p]] if (p, j) in edges else core_map[p] in host[z])}
            for j, p in enumerate(PARENTS, 10)]


def matching(options):
    """Kuhn augmentations. Returns a maximum matching, indexed by the seven leaves."""
    owner = {}

    def augment(j, visited):
        for v in sorted(options[j] - visited):
            visited.add(v)
            if v not in owner or augment(owner[v], visited):
                owner[v] = j
                return True
        return False

    for i in range(len(options)):
        augment(i, set())
    return {i: v for v, i in owner.items()}


def embedding(edges, host, images):
    return len(set(images)) == len(images) == 17 and all(images[v] in host[images[u]] for u, v in edges)


def run(positive):
    edges, host = case(positive)
    connected, lo, hi = profile(edges, host)
    initial = candidates(edges, host, CORE)
    a, b = initial[0], initial[3]
    n_matched = len(matching(initial))
    assert (len(a), len(b), len(a | b), n_matched) == ((3, 3, 4, 6) if positive else (3, 3, 3, 5))
    # Enumerate both labelled parents, including the unchanged placement. The
    # other eight core vertices stay fixed. Each matching may reassign every leaf.
    best = [0, 0, 0]
    first = {}
    for x, y in permutations(sorted(set(range(N)) - FIXED), 2):
        mapping = (x, y, *CORE[2:])
        if not all(mapping[v] in host[mapping[u]] for u, v in PATH):
            continue
        n_moves = (x != 0) + (y != 1)
        opts = candidates(edges, host, mapping)
        match = matching(opts)
        best[n_moves] = max(best[n_moves], len(match))
        if len(match) == 7 and n_moves not in first:
            images = (*mapping, *(match[i] for i in range(7)))
            if n_moves == 1 and x == 0:
                continue
            assert embedding(edges, host, images)
            first[n_moves] = images
    assert best == ([6, 7, 7] if positive else [5, 5, 7])
    # Construct the two witnesses using the general lemmas. The leaves at 9
    # remain at 14 and 15 in both constructions.
    reserved = {14, 15}
    pool = set(range(10, N)) - (a | b | reserved)
    if positive:
        new_a = next(z for z in sorted(pool) if len(host[z] & pool) >= 2)
        left = (0, *sorted(host[new_a] & pool)[:2])
        witness = (new_a, *CORE[1:], *left, 11, 12, 14, 15)
    else:
        compatible = pool & host[2]
        assert len(compatible) >= 2*2 and len(pool) >= 3+2+1
        new_b = next(z for z in sorted(compatible) if len(compatible - host[z] - {z}) >= 2)
        right = tuple(sorted(compatible - host[new_b] - {new_b})[:2])
        left = tuple(sorted(pool - {new_b, *right})[:3])
        witness = (1, new_b, *CORE[2:], *left, *right, 14, 15)
    assert embedding(edges, host, witness)
    moves = 1 if positive else 2
    assert moves in first
    print(('favourable' if positive else 'opposite'), 'connected four-sets', connected,
          'admissible 0; outdegree range', (lo, hi), '; A,B', sorted(a), sorted(b),
          '; max leaves by moves', best, '; witness', witness)
    return witness, [sum(1 << j for j in out) for out in host]


def pinned():
    """Reverse the remaining eligible arcs from 2 into the missed set."""
    edges, host = case(False)
    for z in range(13, 32):
        host[2].discard(z)
        host[z].add(2)
    connected, lo, hi = profile(edges, host)
    assert host[2] - FIXED == {1}
    best = [0, 0, 0, 0]
    pair_best = 0
    witnesses = {}
    for x, y, z in permutations(sorted(set(range(N)) - set(CORE[3:])), 3):
        moved = tuple(i for i, w in enumerate((x, y, z)) if i != w)
        mapping = (x, y, z, *CORE[3:])
        if not all(mapping[v] in host[mapping[u]] for u, v in PATH):
            continue
        match = matching(candidates(edges, host, mapping))
        best[len(moved)] = max(best[len(moved)], len(match))
        if z == 2:
            pair_best = max(pair_best, len(match))
        if len(match) == 7 and moved not in witnesses:
            images = (*mapping, *(match[i] for i in range(7)))
            assert embedding(edges, host, images)
            witnesses[moved] = images
    assert best == [5, 5, 7, 7] and pair_best == 5
    print('pinned connected four-sets', connected, 'admissible 0; outdegree range',
          (lo, hi), '; max with only 0,1 free', pair_best, '; max with 0,1,2 free by moves',
          best, '; witness', witnesses[1, 2])
    return witnesses[1, 2]


def check_lean_tables():
    """Compare the independently generated data with the kernel-checked source."""
    root = Path(__file__).resolve().parent
    finite = (root / 'Sumner_HallOrder17.lean').read_text()

    def numbers(text, pattern):
        group = re.search(pattern, text, re.DOTALL)
        assert group, pattern
        return tuple(map(int, re.findall(r'\d+', group[1])))

    for positive, tag in ((True, 'Good'), (False, 'Hard')):
        arcs, _ = case(positive)
        witness, rows = run(positive)
        tree = [sum(1 << j for i, j in arcs if i == u) for u in range(17)]
        for name, expected in (('tree', tree), ('host', rows), ('copy', witness)):
            pattern = rf'def {name}{tag} : List [^:]*:=\s*\[([^\]]+)\]'
            assert numbers(finite, pattern) == tuple(expected)
    hard = (root / 'Sumner_HallPinned.lean').read_text()
    assert numbers(hard, r'def pinnedCopy.*?:=\s*\(\[([^\]]+)\]') == pinned()
    print('Lean tables and all three witness maps agree.')


if __name__ == '__main__':
    check_lean_tables()
