"""Derive the bounds for the pilot with leaf 15 removed, and then without its root."""
import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '52'))
from make_pilot import PILOT, tree
from port_emit import Writer, commit_outputs, file_text
from port_search import bound, graph, normalized, req, strategy


def generate():
    row = json.loads((HERE.parent / '52' / 'seed.json').read_text())
    assert row['id'] == PILOT
    original = tree(row)
    core = graph(range(15), [(i, j) for i, j in original[1] if i != 15 and j != 15])
    forest = normalized(graph(range(1, 15), [(i, j) for i, j in core[1] if i and j]))
    w = Writer()
    name = w.declare(forest)
    assert bound(forest) <= 18
    proof = w.prove(forest)
    w.put(f'abbrev forest := {name}', 'theorem forest_bound : Universal (edge forest) 18 := by',
          f'  intro V _ R ht room; exact {proof} R ht (by omega)')
    name = w.declare(core)
    plan = strategy(core, 28, [req(core, i) for i in core[0]], (0, 8))
    assert plan is not None
    lines = w.cross(core, 28, plan)
    w.put(f'abbrev core := {name}', 'theorem core_bound : Universal (edge core) 28 :=', *['  '+l for l in lines])
    print('15-vertex core at 28 and 14-vertex forest at 18.', flush=True)
    return {'Sumner_PilotPruned.lean': file_text(['Sumner_PortPilot'], 'PilotPruned', w.blocks)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    commit_outputs(HERE, generate(), args.write)
