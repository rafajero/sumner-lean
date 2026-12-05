"""Check alternating origin detection and simultaneous core displacements."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "72"))
from verify_exchange import CORE, N, PATH, direct_rank, grouped_rank, matching, pinned_host, pools_at, profile


def reachable(rows, assignment):
    """Breadth-first search from all unmatched leaves, with one owner per used site."""
    owner = {v: i for i, v in assignment.items()}
    if len(owner) != len(assignment):
        raise ValueError("Repeated site in the starting matching")
    seen = set(range(len(rows))) - assignment.keys()
    queue = list(sorted(seen))
    for i in queue:
        for v in sorted(rows[i] & owner.keys()):
            j = owner[v]
            if j not in seen:
                seen.add(j)
                queue.append(j)
    return seen


def small_matchings(rows):
    """All partial injections, including the empty one."""
    options = [[None, *sorted(row)] for row in rows]
    for label_sites in product(*options):
        chosen = {i: v for i, v in enumerate(label_sites) if v is not None}
        if len(chosen) == len(set(chosen.values())):
            yield chosen


@lru_cache(maxsize=None)
def small_rank(rows):
    return max(map(len, small_matchings(rows)))


def small_check():
    masks = [frozenset(i for i in range(3) if mask & (1 << i)) for mask in range(8)]
    tested = origins = exits = 0
    for rows in product(masks, repeat=3):
        m = small_rank(rows)
        maxima = [M for M in small_matchings(rows) if len(M) == m]
        reaches = [reachable(rows, M) for M in maxima]
        # The reached leaves, and consequently the productive origins, are independent of M.
        assert all(s == reaches[0] for s in reaches)
        for mask in masks:
            admitted = tuple(r | ({3} if i in mask else set()) for i, r in enumerate(rows))
            gain = small_rank(admitted) > m
            assert all(bool(s & mask) == gain for s in reaches)
            origins += len(maxima)
            for z in range(3):
                old = tuple(r - {z} for r in rows)
                best = small_rank(old)
                U = reachable(old, matching(old))
                actual = small_rank(tuple(r - {z} for r in admitted))
                assert (actual > m) == (best == m and bool(U & mask))
                exits += 1
        tested += 1
    print(f"3 by 3: {tested} old boards, {origins} origin/matching tests, {exits} ordered-exchange tests.")


def displacement(route, z):
    g = list(CORE)
    for a, b in zip(route, route[1:]):
        g[a] = b
    g[route[-1]] = z
    return tuple(g)


def partial_legal(g, hole, host):
    return all(a == hole or b == hole or g[b] in host[g[a]] for a, b in PATH)


def deep():
    edges, host = pinned_host()
    profile(edges, host)
    all_sites = set(range(N))
    free = all_sites - set(CORE)
    parents = (0, 0, 0, 1, 1, 9, 9)
    allowed = [{v for v in all_sites if (p in host[v] if i in (3, 4) else v in host[p])}
               for i, p in enumerate(parents)]
    rows = [r & free for r in allowed]
    M = matching(rows)
    m = len(M)
    exposed = reachable(rows, M)
    origins = {x for x in CORE if any(x in allowed[i] for i in exposed)}
    assert m == 5 and exposed == set(range(5)) and origins == set(CORE)
    print("Deep: initial rank 5, reached leaf labels", sorted(exposed), "productive occupied sites", sorted(origins))

    profiles = {}
    for z in sorted(free):
        signature = tuple(v for v in CORE if z in host[v])
        profiles.setdefault(signature, []).append(z)
    assert list(profiles.values()) == [list(range(10, 13)), list(range(13, 26)), list(range(26, 32))]
    print("Outside-site profiles relative to the initial core: 10..12, 13..25 and 26..31.")

    accepts = set()
    for z in sorted(free):
        reduced = [r - {z} for r in rows]
        Mz = matching(reduced)
        reaches = reachable(reduced, Mz)
        for x in CORE:
            forecast = len(Mz) == m and any(x in allowed[i] for i in reaches)
            direct = [r & ((free - {z}) | {x}) for r in allowed]
            pool = pools_at(host, 0, 1, 9, (free - {z}) | {x})
            new = len(matching(direct))
            assert direct_rank(pool) == grouped_rank(pool) == new and forecast == (new > m)
            if forecast:
                accepts.add((x, z))
    assert accepts == {(x, z) for x in CORE for z in range(13, 32)}
    print("Leaf tests: all 220 ordered pairs checked, 190 preserve a one-leaf gain; exits 13..31 for each origin.")

    movable = sorted(set(CORE) - set(parents))
    minimal = {}
    histogram = Counter()
    adjacent = set()
    attempts = 0
    for k in range(1, len(movable) + 1):
        for route in permutations(movable, k):
            # Every possible destination shares these internal edges and leaf-parent images.
            tail = route[-1]
            partial = displacement(route, route[0])
            attempts += len(free)
            if not partial_legal(partial, tail, host):
                continue
            for z in sorted(free):
                g = displacement(route, z)
                legal = all(g[b] in host[g[a]] for a, b in PATH)
                if not legal:
                    continue
                assert len(set(g)) == len(g) and all(g[p] == p for p in parents)
                actual = grouped_rank(pools_at(host, g[0], g[1], g[9], all_sites - set(g)))
                assert ((route[0], z) in accepts) == (actual > m)
                histogram[k, actual] += 1
                if actual > m:
                    minimal.setdefault(route[0], (route, z))
                    if all(abs(a-b) == 1 for a, b in zip(route, route[1:])):
                        adjacent.add((route, z))
    lengths = {i: len(r) for i, (r, _) in minimal.items()}
    assert lengths == {2: 3, 3: 4, 4: 3, 5: 5, 6: 4, 7: 2, 8: 4}
    assert adjacent == {((7, 8), z) for z in range(26, 32)}
    assert histogram == {(2, 6): 6, (3, 6): 12, (4, 5): 9, (4, 6): 69,
                         (5, 5): 42, (5, 6): 233, (6, 5): 138, (6, 6): 787,
                         (7, 5): 264, (7, 6): 1182}
    print(f"Core: {attempts} simple-chain/destination candidates, {sum(histogram.values())} legal,"
          f" {sum(n for (_, rank), n in histogram.items() if rank > m)} gains.")
    print("Minimum labels moved for each released origin, witness route, final site:")
    for x, (route, z) in sorted(minimal.items()):
        print(x, len(route), route, z)
    print("Restricting consecutive displacements to adjacent core labels leaves exactly", sorted(adjacent))


if __name__ == "__main__":
    small_check()
    deep()
