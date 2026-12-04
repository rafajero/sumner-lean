"""Certify the original marked arc in every near-regular host for all 72 trees."""
import argparse
import csv
from itertools import combinations
import json
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'52'))
from port_emit import commit_outputs, file_text, forward_edges, vector
from make_pilot import pair_row, tree


def leaf_certificate(row, G, tag):
    vertices, edges = tree(row)
    left, right = pair_row(row)['tree_edge']
    leaves = []
    for a, b in edges:
        for p, v, d in ((a, b, True), (b, a, False)):
            if v not in (left, right) and sum(v in e for e in edges) == 1:
                leaves.append((v, p, d))
    (u, p, b), (v, q, _) = next((a, c) for a, c in combinations(leaves, 2) if a[1] != c[1] and a[2] == c[2])
    core = [left, right]+[i for i in vertices if i not in (left, right, u, v)]
    rank = {a: i for i, a in enumerate(core)}
    remaining = [(rank[a], rank[b]) for a, b in edges if a in rank and b in rank]
    adj = [[] for _ in core]
    for a, c in remaining:
        adj[a].append(c)
        adj[c].append(a)
    order = [0]
    parents = {0: 0}
    depth = {0: 0}
    for a in order:
        for c in adj[a]:
            if c not in parents:
                parents[c] = a
                depth[c] = depth[a]+1
                order.append(c)
    assert parents[1] == 0 and len(order) == 14 and len(remaining) == 13
    labels = {a: f'.inl {j}' for a, j in rank.items()}
    labels[u] = '.inr (.inl 0)'
    labels[v] = '.inr (.inr 0)'
    F = 'core'+tag
    T = 'root'+tag
    L = 'labels'+tag
    name = 'semidegree'+tag
    bits = str(b).lower()
    block = f'''def {F} : Edges 14 := {forward_edges(remaining)}

noncomputable def {T} : Rooting (edge {F}) :=
  ⟨0,{vector(parents[i] for i in range(14))},{vector(depth[i] for i in range(14))},
    rfl,by decide,by decide,by decide⟩

noncomputable def {L} : Fin 16 → TwoParents.Nodes (Fin 14) 1 1 :=
  {vector(labels[i] for i in vertices)}

theorem {name} {{V : Type}} [Fintype V] (R : V → V → Prop) (ht : Tournament R) (x y : V)
    (xy : R x y) (deg : Deferred.Semidegree R 14) :
    ∃ f : Fin 16 ↪ V,f {left}=x ∧ f {right}=y ∧ ∀ i j,edge {G} i j → R (f i) (f j) :=
  PortOrder.labelled_leaves (edge {G}) (edge {F}) {T} 1 {rank[p]} {rank[q]} {bits}
    (by decide) (by decide) (by decide) (by decide) ⟨{L},by decide⟩ (by decide)
    {left} {right} rfl rfl R ht x y xy (by simpa using deg)'''
    return name, block


def generate(rows, results):
    blocks = ['''def Regular (z : PortOrder.Entry) : Prop :=
  ∀ (R : Fin 30 → Fin 30 → Prop),Tournament R → ∀ x y,R x y →
    (nb R x).card=15 → (nb R y).card=14 → Deferred.Semidegree R 14 →
    ∃ f : Fin 16 ↪ Fin 30,f z.left=x ∧ f z.right=y ∧ ∀ u v,edge z.tree u v → R (f u) (f v)''']
    flags = []
    for row, res in zip(rows, results, strict=True):
        assert row['id'] == res['mat_id']
        tag = row['id'].split('-')[1]
        entry = 'entry'+tag
        strong = res['unconditional_original_marked']
        if strong:
            body = f'  intro R ht x y xy dx dy _\n  exact {strong} R ht x y xy dx dy'
        else:
            leaf, code = leaf_certificate(row, entry+'.tree', tag)
            blocks.append(code)
            body = f'  intro R ht x y xy _ _ deg\n  exact {leaf} R ht x y xy deg'
        flags.append('regular'+tag)
        blocks.append(f'theorem {flags[-1]} : Regular {entry} := by\n'+body)
    blocks.extend(['''def AllRegular : List PortOrder.Entry → Prop
  | [] => True
  | e::tail => Regular e ∧ AllRegular tail''',
                   'theorem checked_regular : AllRegular catalog :=\n  ⟨'+', '.join(flags+['True.intro'])+'⟩',
                   '''private theorem on_list (L : List PortOrder.Entry) (h : AllRegular L) (i : Fin L.length) : Regular (L.get i) := by
  induction L with
  | nil => exact i.elim0
  | cons a t ih =>
    cases i using Fin.cases with
    | zero => exact h.1
    | succ p => exact ih h.2 p''',
                   '''theorem all_near_regular (i : Fin 72) : Regular (catalog.get i) := on_list catalog checked_regular i'''])
    print('72 unconditional marked conclusions for near-regular hosts; two-leaf certificates:',
          sum(not r['unconditional_original_marked'] for r in results), flush=True)
    return {'Sumner_PortRegularAll.lean': file_text(['Sumner_PortBatch', 'Sumner_PortMarkedLeaves'], 'PortBatch', blocks)}



def check_catalog(rows):
    """Read the Lean edge lists independently of the Python proof generator."""
    source = '\n'.join(path.read_text() for path in sorted(HERE.glob('Sumner_PortCases*.lean')))
    formula = r'^def (g[0-9]+) : Edges ([0-9]+) := (\[[^\n]*\])$'
    graphs = {name: (int(n), [(int(a), int(b)) for a, b in re.findall(r'\(([0-9]+),([0-9]+)\)', edges)])
              for name, n, edges in re.findall(formula, source, re.MULTILINE)}
    entry = re.compile(
        r'^noncomputable def (entry[0-9]+) : PortOrder.Entry where\n'
        r'  id := "([^"]+)"\n  tree := (g[0-9]+)\n  left := ([0-9]+)\n  right := ([0-9]+)\n'
        r'  size := \(PortOrder.four ([0-9 ]+)\)\n  budget := \(PortOrder.four ([0-9 ]+)\)', re.MULTILINE)
    entries = entry.findall(source)
    catalog = (HERE / 'Sumner_PortBatch.lean').read_text().split('theorem all_universal', 1)[0]
    assert re.findall(r'\bentry[0-9]+\b', catalog) == [fields[0] for fields in entries]
    assert len(entries) == len({row['id'] for row in rows}) == 72
    for row, (_, mat_id, g, left, right, sizes, budgets) in zip(rows, entries, strict=True):
        n, arcs = graphs[g]
        originals = [tuple(map(int, arc.split('>'))) for arc in row['arcs'].split(',')]
        assert n == 16 and mat_id == row['id'] and sorted(arcs) == sorted(originals)
        assert len(arcs) == len({tuple(sorted(edge)) for edge in arcs}) == 15
        neighbors = [set() for _ in range(n)]
        for a, b in arcs:
            assert 0 <= a < n and 0 <= b < n and a != b
            neighbors[a].add(b)
            neighbors[b].add(a)
        frontier = {0}
        reached = set()
        while frontier:
            reached.update(frontier)
            frontier = set().union(*(neighbors[i] for i in frontier)) - reached
        assert len(reached) == n
        pair = next(p for p in row['proof']['pairs'] if p['scores'] == [15, 14])
        pivot = (int(left), int(right))
        assert pivot in arcs and list(pivot) == pair['tree_edge']
        assert list(zip(map(int, sizes.split()), map(int, budgets.split()))) == list(map(tuple, pair['requirements']))
    print('Independent source check: 72 distinct labelled trees; all 1080 arcs, pivot labels, '
          'forest sizes and published budgets match Mat; catalogue order verified.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument('--write', action='store_true')
    m.add_argument('--check', action='store_true')
    args = p.parse_args()
    rows = [json.loads(s) for s in (HERE/'records.jsonl').read_text().splitlines()]
    with (HERE/'results.csv').open() as f:
        results = list(csv.DictReader(f))
    commit_outputs(HERE, generate(rows, results), args.write)
    if args.check:
        check_catalog(rows)
