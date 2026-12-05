"""Certify the two saved bounds on the 121 original sites of round 66."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '62'))
from screen import bound, file_text, lean_list, normalized, sites, template, tree, vector
from leaf_catalog import Reuse, delete


def one_site(writer, index, row, pivot, direction, original):
    labels, branch, [root], leaves = template(row, pivot, direction)
    B = bound(branch)
    assert len(labels) == 12 and len(leaves) == 3
    assert (index, row['id'], pivot, direction, B) == (
        int(original['index']), original['mat_id'], int(original['pivot']),
        int(original['outgoing']), int(original['B']),
    )
    sources = []
    for w in branch[0]:
        if w != root and all(v != w for _, v in branch[1]):
            removed = delete(branch, w)
            sources.append((bound(normalized(removed)), w, removed))
    C, source, removed = min(sources)
    g = writer.declare(tree(row))
    f = writer.declare(branch)
    fh = writer.prove(branch)
    d = writer.declare(normalized(removed))
    dh = writer.prove(normalized(removed))
    leaf_names = vector(leaves)
    roles = {v: f'.inl (some {i})' for i, v in enumerate(labels)}
    roles.update({v: f'.inr {j}' for j, v in enumerate(leaves)})
    roles[pivot] = '.inl none'
    indices = vector(roles[v] for v in range(16))
    surviving = {v: i for i, v in enumerate(removed[0])}
    cut_indices = vector(surviving.get(v, 0) for v in branch[0])
    order = max(B, C + 2)
    tag = f'site{index:03d}'
    b = str(bool(direction)).lower()
    writer.put(f'def {tag}Leaves : Fin 3 ↪ Fin 16 := ⟨{leaf_names},by decide⟩',
               f'def {tag}Labels : Fin 16 ↪ Option (Fin 12) ⊕ Fin 3 := ⟨{indices},by decide⟩',
               '',
               f'def {tag} : ForkSavings.Site :=',
               f'  ForkSavings.siteFrom "{row["id"]}" {g} {pivot} {b} {tag}Leaves {f} {root} {source} {tag}Labels',
               '    (by decide) (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide)',
               f'    (by decide) (by decide) (B:={B}) (C:={C}) (by exact @{fh})',
               f'    (RootSlack.without_certificate {f} {source} {d} {cut_indices}',
               f'      (by decide) (by decide) (by exact @{dh}))')
    # Interchangeable leaves retain the three original Mat labels in the map above.
    return index, row['id'], pivot, direction, labels[root], ' '.join(map(str, leaves)), labels[source], B, C, B-12, order-12, tag


def outputs():
    original = list(csv.DictReader((HERE.parent / '62' / 'sites.csv').open()))
    chosen = [(row, pivot, direction) for a, row, pivot, direction in sites() if a == 3]
    assert len(chosen) == len(original) == 121 and len({row['id'] for row, _, _ in chosen}) == 95
    size = 18
    groups, rows, files = [], [], {}
    for start in range(0, len(chosen), size):
        ns = f'ForkSavingsGroup{start//size}'
        writer = Reuse()
        for index in range(start, min(start + size, len(chosen))):
            row, pivot, direction = chosen[index]
            data = one_site(writer, index, row, pivot, direction, original[index])
            rows.append((*data[:-1], ns + '.' + data[-1]))
        module = 'Sumner_' + ns
        groups.append(module)
        files[module + '.lean'] = file_text(['Sumner_ForkSavingsLabels', 'Sumner_RootSlackLabels'], ns, writer.blocks)
    assert max(row[10] for row in rows) == 10
    data = StringIO()
    table = csv.writer(data, lineterminator='\n')
    table.writerow(('index', 'mat_id', 'pivot', 'outgoing', 'branch_root', 'fork_labels', 'source',
                    'branch_bound', 'deleted_bound', 'threshold_2n_minus_4', 'threshold_2n_minus_6', 'site'))
    table.writerows(rows)
    files['sites.csv'] = data.getvalue()
    catalogue = [
        'def catalogue : List Site := ' + lean_list(row[-1] for row in rows),
        '''theorem all_121_two (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ)
    (enough : (catalogue.get i).first ≤ t) :
    Universal (Labelled (edge (catalogue.get i).base) (catalogue.get i).pivot
      (catalogue.get i).outgoing (catalogue.get i).leaves q s t) (28+2*t) :=
  (catalogue.get i).saveTwo q s t enough''',
        '''theorem all_121_four (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ)
    (enough : (catalogue.get i).improved ≤ t) :
    Universal (Labelled (edge (catalogue.get i).base) (catalogue.get i).pivot
      (catalogue.get i).outgoing (catalogue.get i).leaves q s t) (26+2*t) :=
  (catalogue.get i).saveFour q s t enough''',
        '''theorem maximum_threshold (i : Fin 121) : (catalogue.get i).improved ≤ 10 := by
  have all : ∀ j : Fin 121,(catalogue.get j).improved ≤ 10 := by decide
  exact all i''',
        '''theorem uniform (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ) (enough : 10 ≤ t) :
    Universal (Labelled (edge (catalogue.get i).base) (catalogue.get i).pivot
      (catalogue.get i).outgoing (catalogue.get i).leaves q s t) (26+2*t) :=
  all_121_four i q s t ((maximum_threshold i).trans enough)''',
    ]
    files['Sumner_ForkSavingsCatalogue.lean'] = file_text(groups, 'ForkSavings', catalogue)
    return files


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    options = parser.parse_args()
    for name, contents in outputs().items():
        path = HERE / name
        if options.write:
            path.write_text(contents)
        elif path.read_text() != contents:
            raise ValueError(name)
