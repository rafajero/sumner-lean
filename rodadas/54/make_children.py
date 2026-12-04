"""Certify all one-leaf extensions of the round-52 pilot and their labelled transports."""
import argparse
import csv
import json
import sys
from io import StringIO
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '49'))
from make_near import adjacency, rooted
sys.path.insert(0, str(HERE.parent / '52'))
from make_pilot import PILOT, tree
from port_emit import Writer, commit_outputs, file_text, lean_list
from port_search import graph, req, strategy


def verify_class_count(graphs, rows):
    """Independent directed color refinement distinguishes the representatives."""
    neighborhoods = [
        [([v for u, v in edges if u == i], [u for u, v in edges if v == i])
         for i in vertices] for vertices, edges in graphs
    ]
    colors = [[0] * len(g) for g in neighborhoods]
    while True:
        keys = [
            [(color[i], tuple(sorted(color[v] for v in out)), tuple(sorted(color[v] for v in inc)))
             for i, (out, inc) in enumerate(neighbors)]
            for color, neighbors in zip(colors, neighborhoods)
        ]
        palette = {key: i for i, key in enumerate(sorted({key for group in keys for key in group}))}
        new_colors = [[palette[key] for key in group] for group in keys]
        if new_colors == colors:
            break
        colors = new_colors
    signatures = [tuple(sorted(color)) for color in colors]
    for j, row in enumerate(rows):
        for i in range(j):
            assert (signatures[i] == signatures[j]) == (rows[i][2] == row[2])


def generate():
    row = json.loads((HERE.parent / '52' / 'seed.json').read_text())
    assert row['id'] == PILOT
    base = tree(row)
    w = Writer()
    reps = {}
    graphs = []
    rows = []
    dispatcher = []
    blocks = []
    for p in base[0]:
        for outward in (False, True):
            b = str(outward).lower()
            tag = str(p) + ('Out' if outward else 'In')
            leaf = (p, 16) if outward else (16, p)
            child = graph(range(17), base[1] + (leaf,))
            graphs.append(child)
            adj = adjacency(child)
            key, order = min(rooted(adj, v) for v in child[0])
            if key not in reps:
                g = w.declare(child)
                plan = strategy(child, 32, [req(child, i) for i in child[0]], (0, 8))
                assert plan is not None
                lines = w.cross(child, 32, plan)
                w.put(f'theorem case{tag} : Universal (edge {g}) 32 :=', *['  ' + l for l in lines])
                reps[key] = tag, child, order, g
            representative, target, labels, g = reps[key]
            rename = dict(zip(order, labels))
            assert sorted(rename.values()) == list(range(17))
            assert {(rename[i], rename[j]) for i, j in child[1]} == set(target[1])
            vals = [rename[i] for i in base[0]]
            m = 'map' + tag
            local = 'at' + tag
            blocks.extend([f'private noncomputable def {m} (v : Option (Fin 16)) : Fin 17 :=\n'
                           f'  v.elim {rename[16]} ({lean_list(map(str, vals))} : List (Fin 17)).get',
                           f'private theorem {local} : Universal (LeafStep.Child (edge PortPilot.seed) {p} {b}) 32 :=\n'
                           f'  @LeafStep.labelled 16 32 PortPilot.seed {p} {b} {g} {m} (by decide)\n'
                           f'    (fun a ha => of_decide_eq_true (List.all_eq_true.mp (show PortPilot.seed.all (fun a =>\n'
                           f'      decide (edge {g} ({m} (some a.1)) ({m} (some a.2))))=true by decide) a ha))\n'
                           f'    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @case{representative})'])
            rows.append([p, b, representative, ' '.join(str(rename[i]) for i in range(17))])
            dispatcher.append(local)
    verify_class_count(graphs, rows)
    blocks.append('theorem all_children (p : Fin 16) (b : Bool) :\n'
                  '    Universal (LeafStep.Child (edge PortPilot.seed) p b) 32 := by\n'
                  '  intro V _ R ht room\n  have h : ' + ' ∨ '.join(f'p={i}' for i in base[0]) +
                  ' := by omega\n  rcases h with ' + '|'.join(['rfl'] * 16) + ' <;> cases b\n' +
                  '\n'.join('  · exact ' + name + ' R ht room' for name in dispatcher))
    outputs = {}
    previous = ['Sumner_PortPilot']
    for offset in range(0, len(w.blocks), 145):
        name = 'Sumner_PilotChildren' + str(offset // 145 + 1).zfill(2)
        outputs[name + '.lean'] = file_text(previous, 'PilotChildren', w.blocks[offset:offset + 145])
        previous = [name]
    outputs['Sumner_PilotChildrenAll.lean'] = file_text(previous, 'PilotChildren', blocks)
    csvout = StringIO()
    cw = csv.writer(csvout, lineterminator='\n')
    cw.writerow(['parent', 'parent_to_leaf', 'representative', 'label_map_0_through_16'])
    cw.writerows(rows)
    outputs['extensions.csv'] = csvout.getvalue()
    print(f'{len(rows)} labelled extensions, {len(reps)} oriented isomorphism classes at host order 32.', flush=True)
    return outputs


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    commit_outputs(HERE, generate(), args.write)
