"""Regenerate the labelled pilot and its fifteen overlap counts."""
import argparse
import csv
from io import StringIO
import json
from pathlib import Path
from port_emit import Writer, choose_single, commit_outputs, file_text, four, rule_list
from port_search import graph, orders, req, sh

HERE = Path(__file__).resolve().parent
PILOT = 'c16-028385219'


def tree(row):
    return graph(range(16), [tuple(map(int, arc.split('>'))) for arc in row['arcs'].split(',')])


def pair_row(row):
    return next(p for p in row['proof']['pairs'] if p['scores'] == [15, 14])


def generate():
    row = json.loads((HERE/'seed.json').read_text())
    assert row['id'] == PILOT and row['proof']['scores'] == [14, 15]
    t = tree(row)
    p = pair_row(row)
    x, y = p['tree_edge']
    shape = sh(t, x, y)
    w = Writer()
    g = w.declare(t)
    order, needs = next((o, c) for o, c in orders(shape) if max(c) <= 14)
    tag = w.pair(t, x, y, order, needs)
    singles = choose_single([req(t, i) for i in t[0]], 30, set(range(30))-{14, 15})
    assert singles is not None
    roots = rule_list([w.pivot(t, i) for i in singles], 'Rule', g)
    public = [f'abbrev seed := {g}',
              f'''theorem marked (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)
    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f {x}=x ∧ f {y}=y ∧ ∀ u v,edge seed u v → R (f u) (f v) :=
  PortOrder.on_balanced_arc {tag} {x} {y} rfl rfl (by decide) R ht x y xy dx dy''',
              f'theorem pilot : Universal (edge seed) 30 :=\n  PortOrder.balanced {roots} {tag} (by decide) (by decide)']
    table = StringIO()
    csvout = csv.writer(table, lineterminator='\n')
    csvout.writerow(['t', 'left_in_right_in', 'left_in_right_out', 'left_out_right_in',
                    'left_out_right_out', 'branch_order', 'available_at_least', 'forest_costs'])
    for k in range(15):
        used = 0
        avail = []
        for i in order:
            avail.append(14-used)
            used += shape[i][0]
        assert all(a >= shape[i][1] for a, i in zip(avail, order))
        csvout.writerow([k, k, 14-k, 14-k, k, ' '.join(map(str, order)),
                        ' '.join(map(str, avail)), ' '.join(str(shape[i][1]) for i in order)])
    files = {'Sumner_PortPilotPieces.lean': file_text(['Sumner_PortTables', 'Sumner_PortSmall'], 'PortPilot', w.blocks),
             'Sumner_PortPilot.lean': file_text(['Sumner_PortPilotPieces'], 'PortPilot', public), 'tables.csv': table.getvalue()}
    print('15 overlap tables; pivot', x, y, 'ports', order,
          'sizes and proved budgets', shape, 'single pivots', singles, flush=True)
    return files


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    commit_outputs(HERE, generate(), args.write)
