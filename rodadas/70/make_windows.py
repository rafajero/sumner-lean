"""Search the three finite windows and regenerate their labelled Lean certificates."""
import argparse
import csv
from collections import defaultdict
from io import StringIO
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '69'))
from make_fork_pilots import fork
from screen import canonical, file_text, graph, quick, sites, template, vector
from certificates import Certificates, bank
from port_emit import lean_list, rule_list
from port_search import req, residual_scores, single_schedule, strategy, window


def flag(value):
    return str(bool(value)).lower()


def cases(t):
    groups = defaultdict(list)
    for i, (_, row, p, d) in enumerate(entry for entry in sites() if entry[0] == 3):
        _, branch, [x], _ = template(row, p, d)
        for sign in (0, 1):
            target = fork(branch, x, t, sign)
            groups[canonical(target)[0]].append((i, sign, row['id'], p, d, target))
    return groups


def growing(target, M, needs):
    scores = residual_scores(M, needs)
    if scores:
        for flip in (False, True):
            tree = graph(target[0], [(v, u) for u, v in target[1]]) if flip else target
            lo, hi = (M-1-scores[-1], M-1-scores[0]) if flip else (scores[0], scores[-1])
            steps = single_schedule(tree, M, lo, hi)
            if steps is not None:
                return flip, lo, hi, steps
    return None


def classify(target, M):
    key = canonical(target)[0]
    if key in bank() and bank()[key][0] <= M:
        return 'bank'
    for cap in (12, 14):
        found = quick(target, M, cap)[0]
        if found:
            return found
    needs = [req(target, v) for v in target[0]]
    if window(M, needs):
        return 'full-window'
    if growing(target, M, needs):
        return 'full-schedule'
    if strategy(target, M, needs) is not None:
        return 'full-cross'
    return '.'


def emit(writer, target, M, tag, method):
    if not method.startswith('full-'):
        for cap in (12, 14):
            if method == 'bank' or quick(target, M, cap)[0] == method:
                result = writer.witness(target, M, cap)
                assert result
                return result
        raise ValueError((tag, method))
    g = writer.declare(target)
    name = 'proof' + tag
    needs = [req(target, v) for v in target[0]]
    if method == 'full-window':
        _, lo, hi, ix = window(M, needs)
        rs = rule_list([writer.pivot(target, v) for v in ix], 'Rule', g)
        body = [f'by_window {rs} {M} {lo} {hi} (by decide) (by decide)']
    elif method == 'full-cross':
        body = writer.cross(target, M, strategy(target, M, needs))
    else:
        assert method == 'full-schedule'
        body = writer.growth(target, M, growing(target, M, needs))
    writer.put(f'theorem {name} : Universal (edge {g}) {M} :=', *['  ' + line for line in body])
    _, order, flip = canonical(target)
    return M, g, name, order, flip


def old_names():
    result = {}
    for file in sorted((HERE.parent / '69').glob('Sumner_ForkSavingsGroup*.lean')):
        ns = file.stem.removeprefix('Sumner_')
        pattern = r'ForkSavings\.siteFrom "[^"]+" (g\d+) (\d+) (true|false) (site\d+)Leaves (g\d+) (\d+)'
        for base, pivot, direction, tag, branch, root in re.findall(pattern, file.read_text()):
            result[int(tag[4:])] = (ns, base, int(pivot), direction, tag, branch, int(root))
    assert len(result) == 121
    return result


def module_name(t, group):
    return f'ShortT{t}Group{group}'


def make_group(t, group, records, routes, names):
    M = 28 + 2*t
    ns = module_name(t, group)
    writer = Certificates()
    writer.hints, writer.special = {}, {}
    labels, rows = [], []
    for copies in records:
        first, first_sign, _, _, _, rep = copies[0]
        method = routes[first, first_sign]
        hit = emit(writer, rep, M, f'r{first}s{first_sign}', method) if method != '.' else None
        for i, s, mat, pivot, direction, target in copies:
            original_sign = s if direction else 1-s
            cell = f'cell{i}s{original_sign}'
            rows.append((i, mat, pivot, original_sign, t, M, first, first_sign, method,
                         ns+'.'+cell if hit else ''))
            if hit is None:
                continue
            _, g, h, f, flip = writer.mapping(target, hit)
            base_ns, base, p, d, tag, F, root = names[i]
            assert p == pivot
            site = f'{base_ns}.{tag}'
            targetF = f'{base_ns}.{F}'
            coords = '(Sum.elim (Sum.elim (Option.elim · '+str(f[12])+' '+vector(f[j] for j in range(12))
            coords += ') '+vector(f[13+j] for j in range(t))+') '+vector(f[13+t+j] for j in range(3))+')'
            local = f'fixed{i}s{s}'
            writer.put(f'theorem {local} : Universal (ForkSavings.Tree (edge {targetF}) {root} {t} {flag(s)}) {M} :=',
                       f'  SingleCatalog.placed _ {g} {coords} {flag(flip)}',
                       f'    (by decide) (by decide) (by exact @{h}) (by decide)')
            writer.put(f'def {cell} : ShortWindow.Cell := ⟨{i},{t},{flag(original_sign)},fun q =>',
                       f'  ForkSavings.catalogue_map (edge {base_ns}.{base}) {p} {d} (edge {targetF}) {root}',
                       f'    {site}Labels {site}Leaves (by decide) (by decide)',
                       f'    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q {flag(original_sign)} {t} {M}',
                       f'    (by exact @{local})⟩')
            labels.append(cell)
    writer.put('def cells : List ShortWindow.Cell := '+lean_list(labels))
    return file_text(['Sumner_ShortWindow'], ns, writer.blocks), rows


def save(path, content, write):
    if write:
        path.write_text(content)
    elif path.read_text() != content:
        raise ValueError(path.name)


def search(t, groups, write):
    lines = []
    for copies in groups.values():
        i, s, *_, target = copies[0]
        lines.append(f'{i}\t{s}\t{classify(target,28+2*t)}\n')
    save(HERE / f'routes{t}.tsv', ''.join(lines), write)


def make(t, groups, write):
    rows = []
    with (HERE / f'routes{t}.tsv').open() as source:
        routes = {(int(i),int(s)):method for i,s,method in csv.reader(source, delimiter='\t')}
    assert len(routes) == len(groups)
    names = old_names()
    for group in range(7):
        records = [v for v in groups.values() if v[0][0]//20 == group]
        content, result = make_group(t, group, records, routes, names)
        save(HERE / f'Sumner_{module_name(t,group)}.lean', content, write)
        rows.extend(result)
        print(t, group, sum(bool(row[-1]) for row in result), flush=True)
    assert len(rows) == 242 and len({(r[0],r[3]) for r in rows}) == 242
    out = StringIO()
    table = csv.writer(out, lineterminator='\n')
    table.writerow(('index','mat_id','pivot','original_sign','t','host','representative','normalized_sign_of_representative','route','lean_cell'))
    table.writerows(sorted(rows))
    save(HERE / f'windows{t}.csv', out.getvalue(), write)


def make_catalogue(write):
    imports = ['Mathlib.Data.List.Nodup',
               *[f'Sumner_{module_name(t,g)}' for t in range(3) for g in range(7)]]
    parts = ['def code (c : Cell) : ℕ := 242*c.leaves.val + 2*c.index.val + c.sign.toNat',
             """private structure Checked (lo hi length : ℕ) where
  rows : List Cell
  size : rows.length = length
  nodup : (rows.map code).Nodup
  within : ∀ k ∈ rows.map code, lo ≤ k ∧ k < hi""",
             """private theorem within_of_all {keys : List ℕ} {lo hi : ℕ}
    (ok : keys.all (fun k => decide (lo ≤ k ∧ k < hi)) = true) :
    ∀ k ∈ keys, lo ≤ k ∧ k < hi :=
  fun k hk => of_decide_eq_true (List.all_eq_true.mp ok k hk)""",
             """private theorem count_in_block {t n : ℕ}
    (b : Checked (242*t) (242*(t+1)) n) (c : Cell) (h : c ∈ b.rows) : c.leaves.val=t := by
  have hk := b.within (code c) (List.mem_map_of_mem code h)
  have hi := c.index.isLt
  cases hs : c.sign <;> simp [code, hs, Bool.toNat] at hk <;> omega""",
             """private def join {lo mid hi a b : ℕ} (left : Checked lo mid a)
    (right : Checked mid hi b) (low : lo ≤ mid) (high : mid ≤ hi) : Checked lo hi (a+b) where
  rows := left.rows ++ right.rows
  size := by rw [List.length_append, left.size, right.size]
  nodup := by
    rw [List.map_append]
    apply left.nodup.append right.nodup
    apply List.disjoint_left.mpr
    intro k h₁ h₂
    exact (Nat.not_lt_of_ge (right.within k h₂).1) (left.within k h₁).2
  within := by
    intro k hk
    rw [List.map_append, List.mem_append] at hk
    rcases hk with h | h
    · obtain ⟨a₁,a₂⟩ := left.within k h
      exact ⟨a₁, lt_of_lt_of_le a₂ high⟩
    · obtain ⟨b₁,b₂⟩ := right.within k h
      exact ⟨le_trans low b₁, b₂⟩"""]

    def row_code(row):
        return 242*int(row['t']) + 2*int(row['index']) + int(row['original_sign'])

    def merged(blocks, name):
        """Build a balanced proof of disjointness and cardinality."""
        if len(blocks) == 1:
            return blocks[0]
        middle = len(blocks)//2
        left, lo, mid, a = merged(blocks[:middle], name+'L')
        right, mid2, hi, b = merged(blocks[middle:], name+'R')
        assert mid == mid2
        parts.append(f'private def {name} : Checked {lo} {hi} {a+b} :=\n'
                     f'  join {left} {right} (by decide) (by decide)')
        return name, lo, hi, a+b

    batches = []
    for t in range(3):
        with (HERE / f'windows{t}.csv').open() as source:
            batch = sorted((r for r in csv.DictReader(source) if r['lean_cell']), key=row_code)
        chunks = [batch[i:i+8] for i in range(0,len(batch),8)]
        blocks = []
        for j, chunk in enumerate(chunks):
            name = f'part{t}_{j:02d}'
            lo = row_code(chunk[0]) if j else 242*t
            hi = row_code(chunks[j+1][0]) if j+1<len(chunks) else 242*(t+1)
            keys = '['+', '.join(str(row_code(r)) for r in chunk)+']'
            refs = ',\n  '.join(r['lean_cell'] for r in chunk)
            parts.append(f'private def {name}Rows : List Cell := [\n  {refs}]')
            parts.append(f'private def {name} : Checked {lo} {hi} {len(chunk)} where\n'
                         f'  rows := {name}Rows\n  size := rfl\n'
                         f'  nodup := by\n    change ({keys} : List ℕ).Nodup\n    decide\n'
                         f'  within := by\n    change ∀ k ∈ ({keys} : List ℕ), {lo} ≤ k ∧ k < {hi}\n'
                         '    apply within_of_all\n    decide')
            blocks.append((name,lo,hi,len(chunk)))
        batches.append(merged(blocks,f'block{t}'))
        parts.append(f'def batch{t} : List Cell := {batches[-1][0]}.rows')
    complete, _, _, total = merged(batches,'complete')
    parts += [
        f'def cells : List Cell := {complete}.rows',
        'theorem cells_eq : cells = batch0 ++ batch1 ++ batch2 := rfl',
        'theorem batch_leaves :\n    '+ ' ∧ '.join(f'(∀ c ∈ batch{t}, c.leaves.val={t})' for t in range(3)) +
            ' :=\n  ⟨'+', '.join(f'count_in_block (t:={t}) {b[0]}' for t,b in enumerate(batches))+'⟩',
        'theorem counts : '+ ' ∧ '.join(f'batch{t}.length={b[3]}' for t,b in enumerate(batches)) +
            f' ∧ cells.length={total} :=\n  ⟨'+', '.join(b[0]+'.size' for b in batches)+f', {complete}.size⟩',
        f'theorem distinct : (cells.map code).Nodup := {complete}.nodup',
        '/-- Every entry is proved on the original labelled graph and for every choice of centre. -/\n'
        'theorem verified (j : Fin cells.length) (q : Equiv.Perm (Fin 3)) :\n'
        '    let c := cells.get j\n'
        '    let a := ForkSavings.catalogue.get c.index\n'
        '    Universal (ForkSavings.Labelled (edge a.base) a.pivot a.outgoing a.leaves q c.sign c.leaves)\n'
        '      (28+2*c.leaves.val) := (cells.get j).bound q'
    ]
    save(HERE / 'Sumner_ShortCatalogue.lean', file_text(imports, 'ShortWindow', parts), write)


def make_bridge(write):
    """Close the sole remaining value below the structural bound at pivot 12 of site 2."""
    from make_fork_pilots import proof
    _, row, p, direction = [entry for entry in sites() if entry[0] == 3][2]
    _, branch, [root], _ = template(row, p, direction)
    assert row['id']=='c16-028354051' and p==12 and direction and root==0
    writer = Certificates()
    writer.hints, writer.special = {}, {}
    for sign in (0, 1):
        target = fork(branch, root, 3, sign)
        g, cert, f, rev, _ = proof(writer, target, 34, f'bridge3s{sign}')
        coords = '(Sum.elim (Sum.elim (Option.elim · '+str(f[12])+' '+vector(f[j] for j in range(12))
        coords += ') '+vector(f[13+j] for j in range(3))+') '+vector(f[16+j] for j in range(3))+')'
        writer.put(f'theorem at_three_{sign} : Universal (ForkSavings.Tree (edge ForkSavingsGroup0.g28) 0 3 {flag(sign)}) 34 :=',
                   f'  SingleCatalog.placed _ {g} {coords} {flag(rev)}',
                   f'    (by decide) (by decide) (by exact @{cert}) (by decide)')
    body = ['open ForkSavings ForkSavingsGroup0', '',
            'theorem all_counts (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ) :',
            '    Universal (Labelled (edge site002.base) site002.pivot site002.outgoing site002.leaves q s t) (28+2*t) := by',
            '  intro V _ R ht room',
            '  by_cases large : 4 ≤ t',
            '  · exact site002.saveTwo q s t large R ht room',
            '  apply catalogue_map (edge site002.base) site002.pivot site002.outgoing (edge ForkSavingsGroup0.g28) 0',
            '    site002Labels site002.leaves (by decide) (by decide)',
            '    (by unfold MixedBrooms.Attachment.Graft.orient; decide) q s t _ _ R ht room',
            '  intro U _ S law size',
            '  have small : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega',
            '  rcases small with rfl|rfl|rfl|rfl <;> cases s']
    for t in range(4):
        for sign in (0, 1):
            name = f'ShortT{t}Group0.fixed2s{sign}' if t<3 else f'at_three_{sign}'
            body.append(f'  · exact {name} S law size')
    text = file_text([f'Sumner_ShortT{t}Group0' for t in range(3)], 'ShortBridge',
                     [*writer.blocks, '\n'.join(body)])
    save(HERE / 'Sumner_ShortBridge.lean', text, write)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('t', type=int, choices=(0,1,2))
    parser.add_argument('--search', action='store_true', help='recompute the routes before emitting proofs')
    parser.add_argument('--write', action='store_true', help='replace the reproducible files')
    args = parser.parse_args()
    groups = cases(args.t)
    if args.search:
        search(args.t, groups, args.write)
    make(args.t, groups, args.write)
    if args.t == 0:
        make_bridge(args.write)
    if args.t == 2:
        make_catalogue(args.write)
