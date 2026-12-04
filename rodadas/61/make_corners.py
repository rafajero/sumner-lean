"""Certify the finite pairs of leaf counts below the degree margin."""
import argparse
import csv
from io import StringIO

from make_pendant import HERE, Reuse, certify, file_text, lean_list, selected, tree, vector
from leaf_catalog import add
from pruned_search import path_proof


def table(columns, rows):
    text = StringIO()
    writer = csv.writer(text, lineterminator='\n')
    writer.writerow(columns)
    writer.writerows(rows)
    return text.getvalue()


def test_corner(writer, base, pivot, outgoing, r, t, extra, tag):
    grown = add(add(base, pivot, outgoing, t), pivot, not outgoing, r)
    budget = 29+2*r+2*t+extra
    name = tag+f'r{r}t{t}e{extra}'
    found = certify(writer, grown, budget, name)
    if found is None:
        graph, proof = writer.declare(grown), 'fixed'+name
        if not path_proof(writer, grown, budget, proof):
            return None
    else:
        graph, proof = found
    old = writer.declare(base)
    labels = ('(Sum.elim (Sum.elim '+vector(range(16))+' '+vector(range(16,16+t))+') '
              +vector(range(16+t,16+t+r))+')')
    term = 'corner'+name
    writer.put(f'theorem {term} : Universal (PendantPivot.Growth (edge {old}) {pivot}'
               f' {str(bool(outgoing)).lower()} {r} {t}) {budget} :=',
               f'  ForestBudget.transport (E:=edge {graph}) ⟨{labels},by decide⟩ (by decide) (by exact @{proof})')
    return term


def close(idx, gap, cost, powers):
    row = f'(PendantCases.catalog.get ({idx} : Fin 63))'
    signature = [f'theorem family{idx} (r t : ℕ) :',
                 f'    Universal (PendantPivot.Growth (edge {row}.tree) {row}.pivot {row}.outgoing r t)',
                 f'      (29+2*r+2*t+{cost}) := by']
    holes = [(r,t) for (r,t) in powers if r+2*t+cost<gap]
    if not holes:
        return '\n'.join(signature+[f'  exact @PendantCases.at_margin {idx} r t {cost} (by change {gap}≤_; omega)'])
    lines = ['  intro V _ R ht room', f'  by_cases enough : {gap}≤r+2*t+{cost}',
             f'  · exact PendantCases.at_margin {idx} r t {cost} enough R ht room',
             '  · have pairs : '+' ∨ '.join(f'(r={r} ∧ t={t})' for r,t in holes)+' := by omega',
             '    rcases pairs with '+'|'.join('⟨rfl,rfl⟩' for _ in holes)]
    for pair in holes:
        amount, theorem = powers[pair]
        assert amount<=cost and theorem
        lines += [f'    · exact {theorem} R ht (by omega)']
    return '\n'.join(signature+lines)


def generate():
    with (HERE/'cases.csv').open() as stream:
        recorded = list(csv.DictReader(stream))
    original, outside, _ = selected()
    sources = original+outside
    assert len(sources)==len(recorded)==63
    files, families, points, catalog, endpoints, imports = {}, [], [], [], [], []
    for idx, ((row,p,b), data) in enumerate(zip(sources,recorded)):
        assert (row['id'],p,b)==(data['mat_id'],int(data['pivot']),int(data['outgoing']))
        gap=int(data['margin'])
        powers={}
        if gap:
            writer=Reuse()
            namespace=f'PendantCorners{idx:02d}'
            for t in range((gap+1)//2):
                for r in range(gap-2*t):
                    direct=gap-r-2*t
                    best, witness=direct,''
                    for e in range(min(2,direct)):
                        proof=test_corner(writer,tree(row),p,b,r,t,e,str(idx))
                        if proof:
                            best, witness=e,namespace+'.'+proof
                            break
                    powers[r,t]=best,witness
                    points.append((row['id'],p,b,r,t,direct,best,witness))
            if any(h for _,h in powers.values()):
                mod='Sumner_'+namespace
                files[mod+'.lean']=file_text(['Sumner_PendantLabels'],namespace,writer.blocks)
                imports.append(mod)
        cost=max((e for e,_ in powers.values()), default=0)
        families.append((data['group'],row['id'],p,b,gap,cost))
        endpoints.append(close(idx,gap,cost,powers))
        catalog.append(f'⟨PendantCases.catalog.get ({idx} : Fin 63),{cost},fun r t => by exact @family{idx} r t⟩')
        print(idx,row['id'],'margin',gap,'extra for all counts',cost,flush=True)
    endpoints += ['noncomputable def closed : List PendantCases.Closed := '+lean_list(catalog),
                  'theorem same_sites : closed.map PendantCases.Closed.site=PendantCases.catalog := rfl',
                  '''theorem all_counts (i : Fin 63) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (closed.get i).site.tree) (closed.get i).site.pivot
      (closed.get i).site.outgoing r t) (29+2*r+2*t+(closed.get i).extra) :=
  (closed.get i).allCounts r t''',
                  '''theorem strong (i : Fin 63) (h : (closed.get i).extra=0) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (closed.get i).site.tree) (closed.get i).site.pivot
      (closed.get i).site.outgoing r t) (29+2*r+2*t) := by
  intro V _ R ht size; exact all_counts i r t R ht (by rw [h]; omega)''']
    external=families[len(original):]
    max_extra=max(r[-1] for r in external)
    count_strong=sum(r[-1]==0 for r in external)
    count_ordinary=sum(r[-1]<=1 for r in external)
    endpoints += [f'''theorem outside_uniform (i : Fin 57) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (closed.get (i.natAdd 6)).site.tree) (closed.get (i.natAdd 6)).site.pivot
      (closed.get (i.natAdd 6)).site.outgoing r t) ({29+max_extra}+2*r+2*t) := by
  have cap : ∀ j : Fin 57, (closed.get (j.natAdd 6)).extra≤{max_extra} := by decide
  intro V _ R ht size; exact all_counts (i.natAdd 6) r t R ht (by have := cap i; omega)''',
                  f'''theorem outside_counts :
    (Finset.univ.filter (fun i : Fin 57 => (closed.get (i.natAdd 6)).extra=0)).card={count_strong} ∧
    (Finset.univ.filter (fun i : Fin 57 => (closed.get (i.natAdd 6)).extra≤1)).card={count_ordinary} := by decide''']
    files['Sumner_PendantFamilies.lean']=file_text(['Sumner_PendantCoverage']+imports,'PendantFamilies',endpoints)
    files['corner_bounds.csv']=table(('mat_id','pivot','outgoing','r','t','degree_extra','best_extra','lean_certificate'),points)
    files['family_bounds.csv']=table(('group','mat_id','pivot','outgoing','margin','extra_for_all_counts'),families)
    return files


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    modes=p.add_mutually_exclusive_group(required=True)
    modes.add_argument('--write',action='store_true')
    modes.add_argument('--check',action='store_true')
    args=p.parse_args()
    for name,value in generate().items():
        path=HERE/name
        if args.write and (not path.exists() or path.read_text()!=value):
            path.write_text(value)
        if path.read_text()!=value:
            raise ValueError(f'Divergent certificate: {name}')
