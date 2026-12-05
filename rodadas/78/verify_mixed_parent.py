"""Cross-check mixed-parent rank by augmenting paths, and the R77 triples by their arcs."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "77"))
import verify_double_cycle as previous


def check_small_boards():
    u = set(range(3))
    subsets = [{v for v in u if mask & (1 << v)} for mask in range(8)]
    checked = 0
    for other in product(subsets, repeat=3):
        r = previous.matching(other)
        for A in subsets:
            B = u - A
            rA = previous.matching([row & A for row in other])
            rB = previous.matching([row & B for row in other])
            for a, b in product(range(4), repeat=2):
                expected = min(a+b+r, len(A)+b+rB, len(B)+a+rA, len(u))
                actual = previous.matching([*other, *[A]*a, *[B]*b])
                assert actual == expected, (other, A, a, b, actual, expected)
                checked += 1
    assert checked == 65536
    print(f"Four-term formula equals augmenting-path rank on {checked:,} small boards.")


def board(host, core, available):
    return [{v for v in available if (v in host[core[q]] if out else core[q] in host[v])}
            for q, out in zip(previous.PARENTS, previous.OUT)]


def check_hosts():
    host = previous.tournament()
    twin = [row.copy() for row in host]
    for z in range(12, 32):
        twin[1].remove(z)
        twin[z].add(1)
    all_dest = set(range(9, 32))
    first_three = set(range(9, 12))
    schedule = [
        (host, [all_dest, set(), set(), all_dest]),
        (twin, [first_three, all_dest-first_three, set(), all_dest]),
    ]
    jobs, hits = 0, 0
    for graph, expected in schedule:
        assert previous.matching(board(graph, previous.CORE, all_dest)) == 7
        for parent, wants in zip([0, 2, 6, 8], expected):
            directions = [s for p, s in zip(previous.PARENTS, previous.OUT) if p == parent]
            a, b = sum(directions), len(directions)-sum(directions)
            exact = set()
            for z in sorted(all_dest):
                core = [z if i == parent else i for i in previous.CORE]
                U = previous.SITES - set(core)
                A, B = U & graph[z], {v for v in U if z in graph[v]}
                assert A.isdisjoint(B) and A | B == U
                rows = board(graph, core, U)
                other = [row for p, row in zip(previous.PARENTS, rows) if p != parent]
                predicted = min(a+b+previous.matching(other),
                                len(A)+b+previous.matching([row & B for row in other]),
                                len(B)+a+previous.matching([row & A for row in other]), len(U))
                assert predicted == previous.matching(rows)
                if predicted == 8 and all(core[v] in graph[core[u]] for u,v in previous.INNER):
                    exact.add(z)
                jobs += 1
            assert exact == wants
            hits += len(exact)
        print("Host" if graph is host else "Twin", "complete destinations for parents (0,2,6,8):",
              tuple(len(x) for x in expected))
    assert (jobs,hits) == (184,92)
    # Direct application of the sufficient simultaneous-placement criterion.
    Z = set(range(12,17))
    other = [row-Z for p,row in zip(previous.PARENTS,
             board(twin, previous.CORE, all_dest | {8})) if p != 8]
    assert previous.matching(other) == 5
    centers = {z for z in Z if len(Z & twin[z]) >= 2 and sum(z in twin[v] for v in Z) >= 1}
    assert centers == {13,14} and Z <= schedule[1][1][3]
    print(f"All {jobs} triples checked, {hits} complete. Twin, parent 8: five other leaves match"
          f" off {sorted(Z)}; internal centers {sorted(centers)}.")
    # A four-vertex source over a directed triangle has no internal (out>=2,in>=1) center.
    four = [{1,2,3},{2},{3},{1}]
    assert all(len(row)<2 or sum(v in s for s in four)<1 for v,row in enumerate(four))
    print("Four sites do not force an internal center with two outgoing and one incoming leaf.")


if __name__ == "__main__":
    check_small_boards()
    check_hosts()
