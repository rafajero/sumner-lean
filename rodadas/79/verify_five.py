"""Independent tests on the original arc lists, using augmenting paths."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "77"))
import verify_double_cycle as prev


def rows_after_move(host, z):
    core = [z, *range(1, 9)]
    free = prev.SITES - set(core)
    assert all(core[v] in host[core[u]] for u, v in prev.INNER)
    return [{v for v in free if (v in host[core[q]] if out else core[q] in host[v])}
            for q, out in zip(prev.PARENTS, prev.OUT)]


def test():
    host = prev.tournament()
    E = set(range(12, 32))
    Z = {9, 10, 11}
    for v in E:
        host[1].remove(v)
        host[v].add(1)
    boards = {z: rows_after_move(host, z) for z in Z}
    for z, rows in boards.items():
        assert rows[5] == rows[6] == Z - {z}
        assert all(E <= rows[i] for i in [3, 4, 7])
        assert rows[0] & E == set(range(12, 17+z))
        assert rows[2] & E == set(range(17+z, 32))

    def capacities(z, w):
        mask = (1 << (z+5)) - 1
        out = (w & mask).bit_count()
        inc = (w & ~mask).bit_count()
        return (w.bit_count() >= 5 and
                (out >= 2 if z < 11 else out >= 1 and inc >= 1))

    checked = 0
    successes = [0, 0, 0]
    for seq in combinations(sorted(E), 5):
        W = set(seq)
        mask = sum(1 << (v-12) for v in W)
        works = {}
        for z in sorted(Z):
            pinned = 2 if z < 11 else 0
            allowed = {0} | (Z - {z}) | W
            board = [row & ({0} if i == pinned else allowed) for i, row in enumerate(boards[z])]
            works[z] = prev.matching(board) == 8
            assert works[z] == capacities(z, mask), (z, W, board)
            successes[z-9] += works[z]
            checked += 1
        assert works[10] or works[11]
    assert checked == 46512
    print(f"All 15,504 five-site sets x 3 destinations: {checked:,} direct matching tests.")
    print("Successful five-site sets for 9, 10, 11:", successes)

    for mask in range(1 << 20):
        assert (capacities(10, mask) or capacities(11, mask)) == (mask.bit_count() >= 5)
    print("Adaptive cutoff checked on all 1,048,576 external subsets by the capacity formula.")


if __name__ == "__main__":
    test()
