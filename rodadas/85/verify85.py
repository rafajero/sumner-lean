"""Independent checks for the labelled family and the two pruned copies of R82."""
from ast import literal_eval
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROUNDS = HERE.parent


def numbers_after(source, marker):
    return literal_eval(re.search(r"\[[\d, ]+\]", source.split(marker, 1)[1]).group())


def family_check():
    source = (HERE / "Sumner_FamilyPivots85.lean").read_text()
    encoded = literal_eval(source.split("def fixed : Edges 14 := ", 1)[1].splitlines()[0])
    core = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16]
    dense = {(core[i], core[j]) for i, j in encoded}
    rows = numbers_after((ROUNDS / "77" / "Sumner_DoubleGate.lean").read_text(), "def treeRows")
    old = {(i, j) for i in range(17) for j in range(17) if rows[i] & (1 << j)}
    rebuilt = dense | {(11, 0), (8, 14), (8, 15)}
    assert old - rebuilt == {(3, 4)} and rebuilt - old == {(4, 3)}
    assert len(rebuilt) == 16
    print("Base tree: exactly 3->4 was replaced by 4->3.")
    for r in range(31):
        for s in range(31):
            order = 2 * (17 + r + s) - 2
            if s <= r + 3 and r <= s + 13:
                assert max(2*s+19, s+20, 14+r+s) + 2*r+5 <= order
                assert 2*s+15 + 2*r+13 <= order
                assert 2*(2*s+11)+3 <= order
            if r == s:
                assert max(2*s+19, s+20, 14+r+s) + 2*r+5 <= 4*r+28
                assert 2*s+15 + 2*r+13 <= 4*r+28
    print("Window arithmetic cross-checked on 961 pairs. Unbounded parameters are proved in Lean.")


def hall_check():
    source = (HERE / "Sumner_HallExample85.lean").read_text()
    host = numbers_after((ROUNDS / "82" / "Sumner_ThreeMoveHost.lean").read_text(), "def hostRows")
    tree = numbers_after((ROUNDS / "77" / "Sumner_DoubleGate.lean").read_text(), "def treeRows")
    labels = numbers_after(source, "def label")
    assert labels == [i for i in range(17) if i != 15]
    copies = [dict(zip(labels, numbers_after(source, "private def "+name), strict=True))
              for name in ("firstCode", "secondCode")]
    edges = {(i, j) for i in range(17) for j in range(17) if tree[i] & (1 << j)}
    assert {e for e in edges if 15 in e} == {(8, 15)}
    used = [set(f.values()) for f in copies]
    for f in copies:
        assert f[8] == 8 and len(set(f.values())) == 16
        assert all(host[f[i]] & (1 << f[j]) for i, j in edges if 15 not in (i, j))
    choices = {x for x in range(32) if host[8] & (1 << x)}
    assert choices <= used[0] and used[0] & used[1] == {8, 9}
    repaired = []
    for x in sorted(choices - {9}):
        assert x not in used[1]
        f = {**copies[1], 15: x}
        assert len(set(f.values())) == 17
        assert all(host[f[i]] & (1 << f[j]) for i, j in edges)
        repaired.append(x)
    assert repaired == [0, 1, 3, 5, 10, 11]
    print("R82: occupied intersection {8,9}. Original copy blocked. Last-leaf positions after deleting 9:", repaired)


if __name__ == "__main__":
    family_check()
    hall_check()
