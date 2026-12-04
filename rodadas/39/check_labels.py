"""Check the exact labelled input trees independently against round 38's census."""
import csv
import re
from pathlib import Path

HERE=Path(__file__).resolve().parent

def edges(file,name):
    s=(HERE/file).read_text()
    match=re.search(rf'^def {name} : Edges 12 := \[([^\]]*)\]',s,re.MULTILINE)
    assert match,name
    found=[tuple(map(int,p)) for p in re.findall(r'\((\d+),(\d+)\)',match[1])]
    assert len(found)==len(set(found))==11
    return set(found)

with (HERE.parent/'38'/'shallow_witnesses.csv').open() as f:
    rows=[r for r in csv.DictReader(f) if r['pivot_verdict']=='outside']
assert len(rows)==15
forward=edges('Sumner_ResidualPieces.lean','g0')
reverse=edges('Sumner_AdjacentResidual.lean','dualTree')
for r,g in zip(rows[:2],(forward,reverse),strict=True):
    assert int(r['n'])==12 and int(r['nonleaves'])==3
    assert g=={tuple(map(int,s.split('>'))) for s in r['arcs'].split()}
assert {(v,u) for u,v in forward}==reverse
print('Both labelled Lean trees match exactly the first two of 15 census residuals.')
