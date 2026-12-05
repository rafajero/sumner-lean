"""Enumerate every simple simultaneous displacement from the six-leaf placement."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import re
import sys

rounds = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(rounds / "73"))
from verify_sites import CORE, N, PATH, grouped_rank, partial_legal, pinned_host, pools_at, profile
from verify17 import candidates, embedding, matching

MIDDLE = (0, 1, 2, 3, 4, 5, 6, 8, 26, 9)
MOBILE = tuple(range(2, 9))
PARENTS = (0, 1, 9)
OLD_LEAVES = {10: 12, 11: 11, 12: 10, 13: 7, 15: 14, 16: 13}


def move(core, route, site):
    """Each label takes the next label's old site, and the last takes the free site."""
    result = list(core)
    for a, b in zip(route, route[1:]):
        result[a] = core[b]
    result[route[-1]] = site
    return tuple(result)


def complete(edges, host, t, z):
    first = move(CORE, (7, 8), t)
    second = move(first, (5, 6), z)
    leaves = (12, 11, 10, 7, 5, 15 if z == 14 else 14, 15 if z == 13 else 13)
    images = (*second, *leaves)
    assert embedding(edges, host, images)
    assert all(first[p] == second[p] == p for p in PARENTS)
    assert len(matching(candidates(edges, host, first))) == 6
    if z >= 15:
        assert all(images[i] == v for i, v in OLD_LEAVES.items())
    return images


def enumerate_chains(edges, host):
    free = sorted(set(range(N)) - set(MIDDLE))
    histogram = Counter()
    shortest = set()
    attempts = 0
    for length in range(1, len(MOBILE) + 1):
        for route in permutations(MOBILE, length):
            attempts += len(free)
            # Arcs not incident to the final label are independent of its destination.
            partial = move(MIDDLE, route, MIDDLE[route[0]])
            if not partial_legal(partial, route[-1], host):
                continue
            for z in free:
                core = move(MIDDLE, route, z)
                if not all(core[v] in host[core[u]] for u, v in PATH):
                    continue
                assert len(set(core)) == len(core) and all(core[p] == p for p in PARENTS)
                match = matching(candidates(edges, host, core))
                rows = pools_at(host, core[0], core[1], core[9], set(range(N)) - set(core))
                rank = len(match)
                assert rank == grouped_rank(rows)
                histogram[length, rank] += 1
                if rank == 7:
                    images = (*core, *(match[i] for i in range(7)))
                    assert embedding(edges, host, images)
                    if length <= 2:
                        shortest.add((route, z))
    assert attempts == 301378
    assert shortest == {((5, 6), z) for z in range(13, 32) if z != 26}
    expected = [(0, 7, 0), (3, 5, 18), (5, 29, 46), (4, 68, 169),
                (28, 239, 392), (39, 340, 842), (25, 254, 582)]
    actual = [tuple(histogram[k, r] for r in (5, 6, 7)) for k in range(1, 8)]
    legal = sum(histogram.values())
    wins = sum(v for (k, r), v in histogram.items() if r == 7)
    assert actual == expected and (legal, wins) == (3095, 2049)
    print(f"{attempts} route/destination pairs, {legal} legal, {wins} with all seven leaves.")
    print("Legal counts by length (ranks 5, 6, 7):", actual)
    print("Shortest gains: label route (5, 6), final site 13..31 except 26; 18 choices.")


def main():
    edges, host = pinned_host()
    profile(edges, host)
    lean = (rounds / "72" / "Sumner_Exchange17.lean").read_text()
    block = re.search(r'def deepRows : List Nat :=\s*\[([^\]]+)\]', lean)
    assert block and list(map(int, re.findall(r'\d+', block[1]))) == [sum(1 << v for v in row) for row in host]
    tree = (rounds / "71" / "Sumner_HallOrder17.lean").read_text()
    block = re.search(r'def treeHard : List \(Nat\) :=\s*\[([^\]]+)\]', tree)
    assert block and list(map(int, re.findall(r'\d+', block[1]))) == [
        sum(1 << v for a, v in edges if a == u) for u in range(17)]
    for core, shared, size in [(CORE, {10, 11, 12}, 5), (MIDDLE, {7, 10, 11, 12}, 6),
                               (move(MIDDLE, (5, 6), 16), {5, 7, 10, 11, 12}, 7)]:
        rows = candidates(edges, host, core)
        assert len(matching(rows)) == size and set().union(*rows[:5]) == shared
    assert 1 in host[5]
    enumerate_chains(edges, host)
    combos = [(t, z) for t in range(26, 32) for z in range(13, 32) if t != z]
    for t, z in combos:
        complete(edges, host, t, z)
    assert len(combos) == 108
    print("All six first destinations extend at each of 18 second destinations (108 pairs).")
    print("Full witness preserving the original six leaf assignments:", complete(edges, host, 26, 16))


if __name__ == "__main__":
    main()
