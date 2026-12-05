"""Close the short windows of two labelled sites at order 2n-4."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '62'))
from screen import bound, file_text, graph, quick, sites, template, vector
from certificates import Certificates
from make_short_gaps import certify

PILOTS = (38, 40)


def fork(branch, root, t, s):
    c = 13 + t
    tips = [(c, c+1), (c, c+2)] if s else [(c+1, c), (c+2, c)]
    return graph(range(16+t), [*branch[1], (12, root), (c, 12),
                               *((12, 13+j) for j in range(t)), *tips])


def proof(writer, target, M, tag):
    for cap in (12, 14):
        method = quick(target, M, cap)[0]
        if method:
            hit = writer.witness(target, M, cap)
            assert hit
            _, g, h, m, rev = writer.mapping(target, hit)
            return g, h, m, rev, method
    chosen = certify(writer, target, M, tag)
    assert chosen, (tag, target, M)
    g, h = chosen
    theorem = writer.blocks[-1]
    method = 'extended-schedule' if 'ScoreSeed.by_scores' in theorem else 'extended-certificate'
    return g, h, dict(enumerate(target[0])), False, method


def pilot(index, row, p, d):
    _, branch, [root], _ = template(row, p, d)
    threshold = bound(branch)-12
    assert threshold == 8 and d == 1
    writer = Certificates()
    writer.hints = {}
    writer.special = {}
    label = f'site{index:03d}'
    own = writer.declare(branch)
    declarations, results = [], []
    for t in range(threshold):
        for s in (0, 1):
            M = 28+2*t
            tag = f'case{index}t{t}s{s}'
            graph_name, cert, f, reverse, method = proof(writer, fork(branch, root, t, s), M, tag)
            placed = '(Sum.elim (Sum.elim (Option.elim · ' + str(f[12]) + ' ' + vector(f[j] for j in range(12))
            placed += ') ' + vector(f[13+j] for j in range(t)) + ') ' + vector(f[13+t+j] for j in range(3)) + ')'
            name = f'cell{t}s{s}'
            writer.put(f'theorem {name} : Universal (Tree (edge {own}) {root} {t} {str(bool(s)).lower()}) {M} :=',
                       f'  SingleCatalog.placed _ {graph_name} {placed} {str(reverse).lower()}',
                       f'    (by decide) (by decide) (by exact @{cert}) (by decide)')
            declarations.append(name)
            results.append((index, row['id'], p, s, t, M, method, name))
    full = [
        'open ForkSavingsGroup2',
        '',
        f'theorem all_counts (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ) :',
        f'    Universal (Labelled (edge {label}.base) {label}.pivot {label}.outgoing {label}.leaves q s t) (28+2*t) := by',
        '  intro V _ R ht room',
        f'  by_cases large : {threshold} ≤ t',
        f'  · exact {label}.saveTwo q s t large R ht room',
        f'  apply catalogue_map (edge {label}.base) {label}.pivot {label}.outgoing (edge {own}) {root}',
        f'    {label}Labels {label}.leaves (by decide) (by decide)',
        '    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q s t _ _ R ht room',
        '  intro U _ S law size',
        '  have small : ' + ' ∨ '.join(f't={t}' for t in range(threshold)) + ' := by omega',
        '  rcases small with ' + '|'.join('rfl' for _ in range(threshold)) + ' <;> cases s',
        *[f'  · exact {name} S law size' for name in declarations],
    ]
    return file_text(['Sumner_ForkSavingsGroup2', 'Sumner_SingleCatalog'], f'ForkSavings.Pilot{index}',
                     ['open ForkSavings', *writer.blocks, '\n'.join(full)]), results


def outputs():
    all_sites = [k for k in sites() if k[0] == 3]
    files, rows = {}, []
    for index in PILOTS:
        _, row, p, d = all_sites[index]
        source, finite = pilot(index, row, p, d)
        files[f'Sumner_ForkSavingsPilot{index}.lean'] = source
        rows.extend(finite)
    out = StringIO()
    table = csv.writer(out, lineterminator='\n')
    table.writerow(('index', 'mat_id', 'pivot', 'outward_fork', 't', 'host', 'search', 'certificate'))
    table.writerows(rows)
    files['pilot_windows.csv'] = out.getvalue()
    return files


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    arguments = parser.parse_args()
    for name, contents in outputs().items():
        path = HERE / name
        if arguments.write:
            path.write_text(contents)
        elif path.read_text() != contents:
            raise ValueError(name)
