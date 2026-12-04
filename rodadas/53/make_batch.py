"""Generate the Lean proofs and row-level audit for the 72 ordinary Mat records."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'52'))
from port_search import graph, groups, normalized, orders, req, residual_scores, sh, single_schedule, strategy
from port_emit import PORTS, Writer, choose_single, commit_outputs, file_text, four, lean_list, rule_list, vector
from make_pilot import PILOT, pair_row, tree

LEDGER_HASH = 'af993c0ae0541227762a835ced0b332d875709715a5a3fdca5c09a84374afb2d'
# Pin the declaration counts of this finite catalogue. A change to the wording
# of an early proof then leaves downstream module boundaries and imports stable.
MODULE_SIZES = (251, 247, 222, 199, 226, 234, 241, 214, 209,
                146, 181, 168, 172, 190, 224, 224, 136)


def selected(row):
    return row['method'] == 'adaptive-packing' and set(row['proof']['scores']) == {14, 15}


def recorded(w, t, row, final):
    tag = row['id'].split('-')[1]
    p = pair_row(row)
    x, y = p['tree_edge']
    gs = groups(t, x, y)
    size = [len(s[0]) for s in gs]
    cost = [c for n, c in p['requirements']]
    assert size == [n for n, c in p['requirements']]
    order, needs = next((o, c) for o, c in orders(tuple(zip(size, cost))) if max(c) <= 14)
    G = w.declare(t)
    names = [w.declare(normalized(s)) for s in gs]
    F = '(PortOrder.forests '+' '.join(names)+')'
    roles = {x: '.inl false', y: '.inl true'}
    for j, s in enumerate(gs):
        for idx, v in enumerate(s[0]):
            roles[v] = f'.inr ⟨{PORTS[j]},({idx} : Fin {size[j]})⟩'
    label = 'roles'+tag
    rule = 'record'+tag
    name = 'entry'+tag
    w.put(f'noncomputable def {label} : Fin 16 → AdaptiveReserve.Nodes (fun p => Fin ({four(size)} p)) :=',
          '  '+vector(roles[v] for v in t[0]))
    w.put(f'noncomputable def {rule} (body : ∀ p,Universal (edge ({F} p)) ({four(cost)} p)) : PortOrder.Rule (edge {G}) :=',
          f'  PortOrder.labelled {G} {four(size)} {four(cost)} {four(needs)} {F} body {label} (by decide)',
          f'    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show {G}.all (fun e =>',
          f'      decide (AdaptiveReserve.Arc id (fun p => edge ({F} p)) ({label} e.1) ({label} e.2)))=true by decide) e he))',
          '    '+lean_list([PORTS[i] for i in order])+' (by decide) (by decide) (by decide) (by decide)')
    w.put(f'noncomputable def {name} : PortOrder.Entry where',
          f'  id := "{row["id"]}"', f'  tree := {G}', f'  left := {x}', f'  right := {y}',
          f'  size := {four(size)}', f'  budget := {four(cost)}', f'  pieces := {F}',
          f'  marked := fun body => PortOrder.on_balanced_arc ({rule} body) {x} {y} rfl rfl (by change ∀ p : Adjacent.Port, {four(needs)} p ≤ 14; decide)',
          f'  universal := by exact @{final}')
    return name, order


def make_case(w, row):
    tag = row['id'].split('-')[1]
    t = tree(row)
    g = w.declare(t)
    p = pair_row(row)
    edge = tuple(p['tree_edge'])
    qs = [req(t, i) for i in t[0]]
    shape = sh(t, *edge)
    fixed = next(((o, c) for o, c in orders(shape) if max(c) <= 14), None)
    singly = choose_single(qs, 30, set(range(30))-{14, 15})
    original_fixed = ''
    if row['id'] == PILOT:
        method = 'pilot'
        result = ['by exact @PortPilot.pilot']
        original_fixed = 'PortPilot.marked'
    else:
        if fixed is not None:
            arc = w.pair(t, *edge, *fixed)
            x, y = edge
            original_fixed = 'marked'+tag
            w.put(f'theorem {original_fixed} (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30)',
                  '    (xy : R x y) (dx : (nb R x).card=15) (dy : (nb R y).card=14) :',
                  f'    ∃ f : Fin 16 ↪ Fin 30,f {x}=x ∧ f {y}=y ∧ ∀ u v,edge {g} u v → R (f u) (f v) :=',
                  f'  PortOrder.on_balanced_arc {arc} {x} {y} rfl rfl (by decide) R ht x y xy dx dy')
        if singly is not None and fixed is not None:
            roots = rule_list([w.pivot(t, i) for i in singly], 'Rule', g)
            result = [f'PortOrder.balanced {roots} {arc} (by decide) (by decide)']
            method = 'balanced'
        else:
            cross = strategy(t, 30, qs, edge)
            if cross is not None:
                result = w.cross(t, 30, cross)
                method = 'crossing' if cross[1] else 'single pivots'
            else:
                ds = residual_scores(30, qs)
                for rev in (False, True):
                    T = graph(t[0], [(v, u) for u, v in t[1]]) if rev else t
                    l, h = (29-ds[-1], 29-ds[0]) if rev else (ds[0], ds[-1])
                    order = single_schedule(T, 30, l, h)
                    if order is not None:
                        break
                assert order is not None, row['id']
                result = w.growth(t, 30, (rev, l, h, order))
                method = 'degree growth'
    final = 'case'+tag
    w.put(f'theorem {final} : Universal (edge {g}) 30 :=', *['  '+x for x in result])
    entry, order = recorded(w, t, row, final)
    return entry, (row['id'], *edge, ' '.join(map(str, order)), ' '.join(str(c) for n, c in p['requirements']),
                   ' '.join(str(c) for n, c in shape), method, original_fixed, final)


def generate(rows):
    assert len(rows) == 72 == len({r['id'] for r in rows}) and all(selected(r) for r in rows)
    w = Writer()
    entries = []
    report = []
    files = {}
    chunks = []
    blocks = []

    def flush():
        if not blocks:
            return
        name = 'Sumner_PortCases'+str(len(chunks)+1).zfill(2)
        deps = [chunks[-1]] if chunks else ['Sumner_PortBatchEntry', 'Sumner_PortPilot']
        files[name+'.lean'] = file_text(deps, 'PortBatch', blocks)
        chunks.append(name)
        blocks.clear()
    for row in rows:
        entry, rec = make_case(w, row)
        entries.append(entry)
        report.append(rec)
        for block in w.blocks:
            blocks.append(block)
            if len(blocks) == MODULE_SIZES[len(chunks)]:
                flush()
        w.blocks.clear()
    assert not blocks and len(chunks) == len(MODULE_SIZES)
    pub = ['noncomputable def catalog : List PortOrder.Entry :=\n  '+lean_list(entries),
           'theorem all_universal (i : Fin 72) : Universal (edge (catalog.get i).tree) 30 := by\n  intro V inst R ht h\n  exact (catalog.get i).universal R ht h',
           '''theorem all_marked (i : Fin 72) (body : ∀ p,Universal (edge ((catalog.get i).pieces p)) ((catalog.get i).budget p))
    (R : Fin 30 → Fin 30 → Prop) (ht : Tournament R) (x y : Fin 30) (xy : R x y)
    (dx : (nb R x).card=15) (dy : (nb R y).card=14) :
    ∃ f : Fin 16 ↪ Fin 30,f (catalog.get i).left=x ∧ f (catalog.get i).right=y ∧
      ∀ u v,edge (catalog.get i).tree u v → R (f u) (f v) :=
  (catalog.get i).marked body R ht x y xy dx dy''']
    files['Sumner_PortBatch.lean'] = file_text([chunks[-1]], 'PortBatch', pub)
    out = StringIO()
    c = csv.writer(out, lineterminator='\n')
    c.writerow(['mat_id', 'left', 'right', 'published_order', 'published_budgets', 'derived_budgets',
               'unconditional_route', 'unconditional_original_marked', 'universal_theorem'])
    c.writerows(report)
    files['results.csv'] = out.getvalue()
    print(f'{len(rows)} targets, {len(chunks)} Lean source batches, {len(w.graphs)} labelled relations.')
    print(Counter(r[-3] for r in report), 'original fixed arc with independent forest bounds',
          sum(bool(r[-2]) for r in report), flush=True)
    return files


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    p.add_argument('--ledger', type=Path)
    args = p.parse_args()
    source = HERE/'records.jsonl'
    if args.ledger:
        raw = args.ledger.read_bytes()
        assert sha256(raw).hexdigest() == LEDGER_HASH
        selected_data = b''.join(line for line in raw.splitlines(keepends=True) if selected(json.loads(line)))
        assert selected_data == source.read_bytes()
    rows = [json.loads(line) for line in source.read_text().splitlines()]
    commit_outputs(HERE, generate(rows), args.write)
