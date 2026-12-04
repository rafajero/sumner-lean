"""Certify the two short extensions and the small branch with the original labels."""
import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '52'))
from make_pilot import tree
from port_search import bound, graph, req, strategy
from port_emit import Writer, commit_outputs, file_text


def generate():
    row = json.loads((HERE.parent / '51' / 'seed.json').read_text())
    assert row['id'] == 'c16-223998902'
    seed = tree(row)
    w = Writer()
    prefix = ['Sumner_PortSmall', 'Sumner_MatAdaptive', 'Sumner_PortTables']
    for r in (1, 2):
        child = graph(range(16 + r), seed[1] + tuple((16 + j, 0) for j in range(r)))
        budget = 30 + 2 * r
        g = w.declare(child)
        plan = strategy(child, budget, [req(child, v) for v in child[0]], (0, 9))
        assert plan is not None, r
        lines = w.cross(child, budget, plan)
        w.put(f'theorem case{r} : Universal (edge {g}) {budget} :=', *['  ' + l for l in lines])
        w.put(f'abbrev axis{r} := {g}')
        print(f'{r} predecessors of zero: {budget}.', flush=True)
    a = graph(range(9), tuple((u, v) for u, v in seed[1] if u < 9 and v < 9))
    assert bound(a) <= 16
    g, proof = w.declare(a), w.prove(a)
    w.put(f'abbrev branch := {g}', 'theorem branch_bound : Universal (edge branch) 16 := by',
          f'  intro V _ R ht room; exact {proof} R ht (by omega)')
    return {'Sumner_TwoPivotBases.lean': file_text(prefix, 'TwoPivotBases', w.blocks)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    commit_outputs(HERE, generate(), args.write)
