"""Emit the complete list of labelled tests and their Lean certificates."""
import argparse
import csv
from io import StringIO
import sys

from sites import HERE, pruned, selected, template
from leaf_catalog import Reuse, bound, canonical, split_at
from make_pilot import tree
from pruned_search import local_proof, path_proof
from port_emit import commit_outputs, file_text, lean_list, rule_list, vector
from port_search import degree_cut, req, window

sys.path.insert(0, str(HERE.parent / '58'))
from make_short_gaps import certify
from batches import regroup

NS = 'PendantCases'
PREFIX = 'Sumner_PendantPieces'
FINAL = 'Sumner_PendantCases.lean'


def fixed(w, T, M, tag):
    """Try balanced cuts first. Every finite decision below emits a kernel-checked rule."""
    G = w.declare(T)
    key, order, flip = canonical(T)
    name = 'fixed' + tag
    hit = w.available.get(key)
    if hit and hit[0] <= M:
        budget, target, proof, old, rev = hit
        labels = dict(zip(order, old))
        w.put(f'theorem {name} : Universal (edge {G}) {M} :=',
              f'  LeafCertificates.relabel {G} {target} {vector(labels[v] for v in T[0])}'
              f' {str(flip != rev).lower()} (by decide) (by decide) (by exact @{proof}) (by decide)')
        return G, name
    if path_proof(w,T,M,name) or (len(T[0])>16 and local_proof(w,T,M,name)):
        w.available[key] = (M,G,name,order,flip)
        return G,name
    if len(T[0])>16:
        # Only exhaust all alternative pivots for short trees of orders 17 and 18.
        # Higher orders use the local certificates or the direct forest bound.
        if len(T[0])>18 or certify(w,T,M,tag) is None:
            return None
        w.available[key] = (M,G,name,order,flip)
        return G,name
    pivots = sorted(T[0], key=lambda p: max(len(c[0]) for side in split_at(T,p) for c in side))
    picked, needs = [], []
    for p in pivots:
        a, b = req(T, p)
        picked.append(p)
        needs.append((a,b))
        if degree_cut(a,b) <= M:
            pivot = w.pivot(T,p)
            w.put(f'theorem {name} : Universal (edge {G}) {M} := by',
                  f'  intro V _ R ht size; exact single {pivot} R ht (by change {degree_cut(a,b)}≤_; omega)')
            break
        schedule = window(M, needs)
        if schedule:
            _, incoming, outgoing, which = schedule
            rules = rule_list([w.pivot(T,picked[j]) for j in which], 'Rule', G)
            w.put(f'theorem {name} : Universal (edge {G}) {M} :=',
                  f'  by_window {rules} {M} {incoming} {outgoing} (by decide) (by decide)')
            break
    else:
        found = certify(w,T,M,tag)
        if found is None:
            return None
    w.available[key] = (M,G,name,order,flip)
    return G,name


def finset(xs):
    return '{'+', '.join(map(str,xs))+'}'


def generate():
    six, outside, screen = selected()
    w = Reuse()
    fixed_cache = {}
    pieces, entries, data, agree = {}, [], [], []
    for origin, sites in [('base',six),('outside',outside)]:
      for row,p,b in sites:
        tag = row['id'][4:]+'v'+str(p)+('o' if b else 'i')
        G = w.declare(tree(row))
        labels, F, roots, opposite = template(row,p,b)
        f, a, d = len(labels), len(opposite), len(roots)
        B = bound(F)
        gap = max(0,B+1-f-a-d)
        Fg, fb = w.declare(F), w.prove(F)
        marks = 'roots'+tag
        w.put(f'def {marks} : Finset (Fin {f}) := {finset(roots)}')
        short = []
        spare = []
        for j in range(B-f):
            T = pruned(F,roots,j)
            M = 2*(f+j)
            if T not in fixed_cache:
                for extra in range(2*B-M+1):
                    result = fixed(w,T,M+extra,tag+'n'+str(j)+'e'+str(extra))
                    if result:
                        fixed_cache[T] = (*result,extra)
                        break
                else:
                    raise ValueError(('even the direct forest bound was missed',tag,j,B))
            J,proof,extra = fixed_cache[T]
            spare.append(extra)
            idx = '(Sum.elim (Option.elim · 0 '+vector(range(1,1+f))+') '+vector(range(1+f,1+f+j))+')'
            pr = 'pruned'+tag+'n'+str(j)
            w.put(f'theorem {pr} : Universal (PendantPivot.Forward (edge {Fg}) {marks} {j}) {M+extra} :=',
                  f'  PendantPivot.pruned_certificate (edge {Fg}) {marks} {J} {idx}'
                  f' (by decide) (by decide) (by exact @{proof})')
            short.append(pr)
        deficit = 'prunedExtra'+tag
        clauses = [f'  | {j} => {cost}' for j,cost in enumerate(spare) if cost]
        w.put(f'def {deficit} : ℕ → ℕ',*clauses,'  | _ => 0')
        arg = "ok" if short else "_ok"
        dispatch = [f'theorem short{tag} (j ext : ℕ) (h : {f}+j<{B}) ({arg} : {deficit} j≤ext) :',
                    f'    Universal (PendantPivot.Forward (edge {Fg}) {marks} j) (2*({f}+j)+ext) := by']
        if short:
            dispatch += ['  have cases : '+' ∨ '.join(f'j={j}' for j in range(len(short)))+' := by omega',
                         '  rcases cases with '+'|'.join('rfl' for _ in short)]
            dispatch += [f'  · change {spare[j]}≤ext at ok; intro V _ R ht size; exact {pr} R ht (by omega)' for j,pr in enumerate(short)]
        else:
            dispatch += ['  omega']
        w.put(*dispatch)
        roles = {v:f'.inl (some {i})' for i,v in enumerate(labels)}
        roles.update({v:f'.inr {i}' for i,v in enumerate(opposite)})
        roles[p] = '.inl none'
        code = 'label'+tag
        w.put(f'def {code} : Fin 16 → Option (Fin {f}) ⊕ Fin {a} := {vector(roles[v] for v in range(16))}')
        flag = str(bool(b)).lower()
        ev = 'case'+tag
        rev = '(edge '+G+')' if b else '(rev (edge '+G+'))'
        body = [f'theorem {ev} (r t extra : ℕ) (_margin : {gap}≤r+2*t+extra) (ok : {deficit} t≤extra) :',
                f'    Universal (PendantPivot.Growth (edge {G}) {p} {flag} r t) (29+2*r+2*t+extra) := by']
        if not b:
            body += [f'  apply PendantPivot.reversed']
        body += [f'  apply PendantPivot.labelled (D:={rev}) (p:={p}) (edge {Fg}) {marks} {a}',
                 f'    ⟨{code},by decide⟩ rfl (by decide)',
                 f'  intro V _ R ht size',
                 f'  exact PendantPivot.at_counts (B:={B}) (a:={a}+r) (t:=t) (extra:=extra) (edge {Fg}) {marks} (by exact @{fb})',
                 f'    (by omega) (by decide) (fun h => by exact @short{tag} t extra h ok)',
                 f'    (fun _ => by rw [Fintype.card_fin,show {marks}.card={d} by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)']
        w.put(*body)
        en = 'site'+tag
        w.put(f'noncomputable def {en} : PendantPivot.Record :=',
              f'  ⟨"{row["id"]}",{G},{p},{flag},{gap},{deficit},fun r t extra h ok => by exact @{ev} r t extra h ok⟩')
        entries.append(en)
        data.append((origin,row['id'],p,b,a,f,d,B,B-f,gap,' '.join(map(str,spare)),en))
        if origin=='base':
            agree.append((en,'PortBatch.entry'+row['id'][4:]+'.tree'))
        print(origin,tag,'forest',B,'pruned extras',spare,'gap',gap,flush=True)
        if len(w.blocks)>=110:
            mod = PREFIX+f'{len(pieces)+1:02d}'
            pieces[mod+'.lean'] = file_text(['Sumner_PendantLabels'],NS,w.blocks)
            w.blocks.clear()
    if w.blocks:
        mod = PREFIX+f'{len(pieces)+1:02d}'
        pieces[mod+'.lean'] = file_text(['Sumner_PendantLabels'],NS,w.blocks)
    cols=('group','mat_id','pivot','outgoing','opposite_leaves','forest_order','branch_roots','forest_bound',
          'threshold','margin','pruned_extras_from_zero','lean_entry')
    stream=StringIO();cw=csv.writer(stream,lineterminator='\n');cw.writerow(cols);cw.writerows(data)
    final=['noncomputable def catalog : List PendantPivot.Record := '+lean_list(entries),
           'theorem original_labels : '+' ∧ '.join(en+'.tree='+src for en,src in agree)+' := by decide',
           f'theorem all_sites (i : Fin {len(entries)}) (r t extra : ℕ) (h : (catalog.get i).margin≤r+2*t+extra) (ok : (catalog.get i).prunedExtra t≤extra) :',
           '    Universal (PendantPivot.Growth (edge (catalog.get i).tree) (catalog.get i).pivot',
           '      (catalog.get i).outgoing r t) (29+2*r+2*t+extra) := (catalog.get i).certified r t extra h ok']
    # Keep related theorem lines in a single Lean declaration.
    base_count=len(six)
    endpoint=[
        f'theorem six_strong (i : Fin {base_count}) (r t : ℕ) :',
        f'    Universal (PendantPivot.Growth (edge (catalog.get (i.castLE (by decide))).tree)',
        '      (catalog.get (i.castLE (by decide))).pivot (catalog.get (i.castLE (by decide))).outgoing r t)',
        '      (29+2*r+2*t) := by',
        f'  have zero : ∀ j : Fin {base_count},(catalog.get (j.castLE (by decide))).margin=0 := by decide',
        f'  have enough : ∀ j : Fin {base_count}, (catalog.get (j.castLE (by decide))).prunedExtra = fun _ => 0 := by\n    intro j\n    have h : ∀ k : Fin 6, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by decide\n    rcases h j with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl',
        '  exact @all_sites (i.castLE (by decide)) r t 0 (by rw [zero i]; omega) (by simp [enough i])']
    external=[
        f'theorem outside_from_one (i : Fin {len(outside)}) (r t : ℕ) (ht : 1≤t)',
        f'    (core : (catalog.get (i.natAdd {base_count})).prunedExtra t≤1) :',
        f'    Universal (PendantPivot.Growth (edge (catalog.get (i.natAdd {base_count})).tree)',
        f'      (catalog.get (i.natAdd {base_count})).pivot (catalog.get (i.natAdd {base_count})).outgoing r t)',
        '      (30+2*r+2*t) := by',
        f'  have bound : ∀ j : Fin {len(outside)},(catalog.get (j.natAdd {base_count})).margin≤3 := by decide',
        f'  intro V _ R law size; exact all_sites (i.natAdd {base_count}) r t 1 (by have := bound i; omega) core R law (by omega)']
    pieces[FINAL] = file_text(['Sumner_PendantLabels'],NS,final[:2]+['\n'.join(final[2:]),'\n'.join(endpoint),'\n'.join(external)])
    files=regroup(pieces,PREFIX,FINAL,NS,['Sumner_PendantLabels'],limit=85)
    files['cases.csv']=stream.getvalue()
    print('outside screen',screen,'checked sites',len(entries),'different labelled pruned trees',len(fixed_cache),flush=True)
    return files


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write',action='store_true');mode.add_argument('--check',action='store_true')
    args=parser.parse_args()
    files=generate()
    for name,data in files.items():
        path=HERE/name
        if args.write and (not path.exists() or path.read_text()!=data):
            path.write_text(data)
    commit_outputs(HERE,files,False)
