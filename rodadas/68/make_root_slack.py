"""Reproduce the labelled marked bounds at order 2n-4 for the 40 sites."""
import argparse
import csv
from functools import cache
from io import StringIO
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '62'))
from screen import bound, file_text, lean_list, normalized, sites, template, tree, vector
from leaf_catalog import Reuse, delete
from pruned_search import path_proof, rooted_paths


class Bounds(Reuse):
    @cache
    def branch(self, branch):
        name = self.declare(branch)
        previous = bound(branch)
        path_bound = 2 * len(branch[0]) - 2
        if path_bound < previous and rooted_paths(branch):
            proof = 'paths' + name
            assert path_proof(self, branch, path_bound, proof)
            return name, proof, path_bound
        return name, self.prove(branch), previous


def translated_site(writer, index, row, pivot, outgoing):
    labels, branch, [root], [old_leaf] = template(row, pivot, outgoing)
    assert len(labels) == 14 and len(branch[1]) == 13
    candidates = []
    for vertex in branch[0]:
        if vertex != root and all(v != vertex for _, v in branch[1]):
            deleted = delete(branch, vertex)
            candidates.append((bound(normalized(deleted)), vertex, deleted))
    cut_bound, source, deleted = min(candidates)
    branch_name, branch_proof, branch_bound = writer.branch(branch)
    cut_name = writer.declare(normalized(deleted))
    cut_proof = writer.prove(normalized(deleted))
    base = writer.declare(tree(row))
    minimum = max(branch_bound, cut_bound + 1) - len(labels)
    tag = f'site{index:02d}'
    proof = tag + 'Proof'
    direction = str(bool(outgoing)).lower()
    original_root = labels[root]
    old_relation = f'(edge {base})' if outgoing else f'(rev (edge {base}))'
    host = 'R ht' if outgoing else '(rev R) (tournament_reverse ht)'
    roles = {v: f'.inl (some {i})' for i, v in enumerate(labels)}
    roles.update({pivot: '.inl none', old_leaf: '.inr 0'})
    cut_roles = {v: i for i, v in enumerate(deleted[0])}
    old_map = vector(roles[v] for v in range(16))
    cut_map = vector(cut_roles.get(v, 0) for v in branch[0])
    clauses = [
        f'theorem {proof} {{V : Type}} [Fintype V] (R : V → V → Prop) (ht : Tournament R)',
        f'    (r t q : ℕ) (enough : {minimum}+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :',
        f'    RootSlack.RootOptions (PendantPivot.Growth (edge {base}) {pivot} {direction} r t)',
        f'      (.inl (.inl {pivot})) (.inl (.inl {original_root})) R (q+1) := by',
    ]
    if not outgoing:
        clauses.append(f'  apply RootSlack.reversed (edge {base}) {pivot} {original_root} R r t (q+1)')
    clauses += [
        f'  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := {old_map}',
        f'  apply RootSlack.labelled (D:={old_relation}) (p:={pivot}) (z:={original_root}) (edge {branch_name}) {root} 1',
        '    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)',
        f'  exact RootSlack.family (edge {branch_name}) {root} {source} (by decide) (by decide)',
        f'    (B:={branch_bound}) (C:={cut_bound}) (a:=1+r) (t:=t) (q:=q) (by exact @{branch_proof})',
        f'    (RootSlack.without_certificate {branch_name} {source} {cut_name} {cut_map}',
        f'      (by decide) (by decide) (by exact @{cut_proof}))',
        '    (by omega) (by rw [Fintype.card_fin]; omega)',
        '    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)',
        f'    {host} (by rw [Fintype.card_fin]; omega)',
        '',
        f'def {tag} : RootSlack.Site :=',
        f'  ⟨"{row["id"]}",{base},{pivot},{original_root},{direction},{minimum},by exact @{proof}⟩',
    ]
    data = (index, row['id'], pivot, original_root, old_leaf, outgoing, labels[source],
            branch_bound, cut_bound, minimum, minimum + 1, f'RootSlackGroup{index//10}.{tag}')
    return '\n'.join(clauses), data


def outputs():
    writer = Bounds()
    chosen = [(row, pivot, direction) for a, row, pivot, direction in sites() if a == 1]
    assert len(chosen) == 40 and len({row['id'] for row, _, _ in chosen}) == 38
    groups = []
    rows = []
    group_proofs = []
    files = {}
    for index, (row, pivot, direction) in enumerate(chosen):
        proof, data = translated_site(writer, index, row, pivot, direction)
        group_proofs.append(proof)
        rows.append(data)
        if (index + 1) % 10 == 0:
            ns = f'RootSlackGroup{index//10}'
            module = 'Sumner_' + ns
            groups.append(module)
            files[module + '.lean'] = file_text(['Sumner_RootSlackBounds'], ns,
                                              ['open RootSlackBounds', *group_proofs])
            group_proofs = []
    files['Sumner_RootSlackBounds.lean'] = file_text(
        ['Sumner_RootSlackLabels', 'Sumner_InputTree'], 'RootSlackBounds', writer.blocks)
    out = StringIO()
    report = csv.writer(out, lineterminator='\n')
    report.writerow(('index', 'mat_id', 'pivot', 'branch_root', 'old_leaf', 'outgoing', 'source',
                     'branch_bound', 'deleted_bound', 'one_root_t', 'two_roots_t', 'site'))
    report.writerows(rows)
    files['sites.csv'] = out.getvalue()
    pilot = [row for row in rows if row[1] == 'c16-224006564']
    assert len(pilot) == 1 and pilot[0][2:5] == (9, 0, 10) and pilot[0][7:11] == (22, 19, 8, 9)
    assert max(row[9] for row in rows) == 12
    catalog = [
        'def catalog : List Site := ' + lean_list(row[-1] for row in rows),
        '''theorem all_40 {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (i : Fin 40) (r t q : ℕ) (enough : (catalog.get i).minimum+q ≤ t)
    (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootOptions (PendantPivot.Growth (edge (catalog.get i).tree) (catalog.get i).pivot
      (catalog.get i).outgoing r t) (.inl (.inl (catalog.get i).pivot))
      (.inl (.inl (catalog.get i).root)) R (q+1) :=
  (catalog.get i).certified R ht r t q enough size''',
        '''theorem maximum_threshold (i : Fin 40) : (catalog.get i).minimum ≤ 12 := by
  have all : ∀ j : Fin 40, (catalog.get j).minimum ≤ 12 := by decide
  exact all i''',
        '''theorem uniform {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (i : Fin 40) (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootOptions (PendantPivot.Growth (edge (catalog.get i).tree) (catalog.get i).pivot
      (catalog.get i).outgoing r t) (.inl (.inl (catalog.get i).pivot))
      (.inl (.inl (catalog.get i).root)) R (q+1) :=
  all_40 R ht i r t q (by have := maximum_threshold i; omega) size''',
    ]
    files['Sumner_RootSlackCatalog.lean'] = file_text(groups, 'RootSlack', catalog)
    return files


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    for name, data in outputs().items():
        path = HERE / name
        if args.write:
            path.write_text(data)
        elif path.read_text() != data:
            raise ValueError(f'different generated file: {name}')
