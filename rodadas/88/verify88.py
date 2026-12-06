"""Recompute all allowed replacements of vertex 3 in the R87 adverse copies."""
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).resolve().parents[1] / "87" / "verify87.py"))
out, V, pred, pruning = (previous[k] for k in ("out", "V", "pred", "pruning"))
assert {arc for arc in pruning if 3 in arc} == {(2, 3), (3, 4)}
counts = []
for f in previous["bad"]:
    parent = f[8]
    allowed = V - set(f) - pred[parent]
    candidates = allowed & (out[f[2]] - out[f[4]])
    assert f[3] in out[parent]
    for x in candidates:
        replacement = f.copy()
        replacement[3] = x
        full = dict(zip(previous["labels"], replacement))
        full[15] = f[3]
        assert len(set(full.values())) == 17 and not pred[parent].intersection(full.values())
        assert all(full[j] in out[full[i]] for i, j in previous["tree"])
    counts.append(len(candidates))
    print(parent, len(allowed & out[f[2]]), len(allowed & out[f[4]]), len(candidates))
assert counts == [8, 7, 7, 9, 6, 6, 6]
