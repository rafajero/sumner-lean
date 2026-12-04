"""Reconstruct the two tree labels and the small forest certificates for the first residual."""
import argparse
import csv
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'41'))
from make_proofs import Certificates,graph,requirements


def generate():
    with (HERE.parent/'44'/'arc_verdicts.csv').open() as f:
        pending={r['canonical'] for r in csv.DictReader(f) if r['arc_verdict']=='outside' and r['published_caterpillar']=='0'}
    with (HERE.parent/'44'/'arc_gaps.csv').open() as f:
        rows=[r for r in csv.DictReader(f) if r['canonical'] in pending]
    first=min(rows,key=lambda r:(int(r['nonleaves']),r['canonical']))
    def arcs(row): return {tuple(map(int,e.split('>'))) for e in row['arcs'].split()}
    original=arcs(first); reverse={(v,u) for u,v in original}
    assert any(arcs(r)==reverse for r in rows)
    target=graph(range(13),original); assert requirements(target,0)==(4,10)
    w=Certificates();w.lines=['import Sumner_PivotPieces','','namespace SumnerLocal.ThreeArmBounds.Pivot.OrderThirteen','open SinkExtension','','/- Labelled forest certificates reconstructed from the first round-44 residual. -/','']
    w.declare(target); rule=w.rule(target,0)
    body_labels=(2,10,11,12)
    body=graph(range(4),[(body_labels.index(x),body_labels.index(y)) for x,y in original if x in body_labels and y in body_labels]); who=w.prove(body)
    bodyname=w.graphs[body]; revname=w.declare(graph(range(13),reverse))
    w.lines += ['abbrev first := g0',f'abbrev inverse := {revname}',f'abbrev part := {bodyname}',
                f'abbrev gate := {rule}',f'theorem part_bound : Universal (edge part) 6 := {who}',
                'theorem reversed (i j) : edge inverse i j ↔ edge first j i := by',
                '  revert i j; decide','','end SumnerLocal.ThreeArmBounds.Pivot.OrderThirteen']
    return '\n'.join(w.lines)+'\n'

if __name__=='__main__':
    parser=argparse.ArgumentParser();group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write',action='store_true');group.add_argument('--check',action='store_true');args=parser.parse_args()
    p=HERE/'Sumner_OrderThirteenPieces.lean'; text=generate()
    if args.write:p.write_text(text)
    else:assert p.read_text()==text
    print('The first residual, the reversed original labels and the four-node component agree with the census.')
