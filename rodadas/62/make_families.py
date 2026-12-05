"""Generate certificates for the entire quadrant, with pointwise additive bounds."""
from certificates import *
from io import StringIO
import argparse,os

def table(cols,rows):
    s=StringIO();w=csv.writer(s,lineterminator='\n');w.writerow(cols);w.writerows(rows);return s.getvalue()
def flag(b):return str(bool(b)).lower()

def cap_proof(tag,capped,mx,gap,n_holes):
    core=tag+'coreCost'
    cost=tag+'cost'
    proof=[f'theorem {tag}cap (r t : ℕ) : {cost} r t≤{capped} := by',
           f'  have core : {core} t≤{mx} := by unfold {core}; '+('split <;> omega' if mx else 'omega'),
           f'  by_cases enough : {gap}≤r+2*t+{capped}',
           f'  · have fallback : max ({core} t) ({gap}-(r+2*t))≤{capped} := by omega',
           f'    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤{capped}) (hb : b≤{capped}) :',
           f'        (if q then a else b)≤{capped} := by split <;> assumption',
           f'    unfold {cost}']
    for _ in range(n_holes):
        proof.append('    refine pick _ _ _ (by decide) ?_')
    cases_r=' ∨ '.join(f'r={i}' for i in range(gap+1))
    cases_t=' ∨ '.join(f't={i}' for i in range(gap//2+1))
    split_r='|'.join(['rfl']*(gap+1))
    split_t='|'.join(['rfl']*(gap//2+1))
    proof.extend(['    exact fallback',f'  · have hr : {cases_r} := by omega',
                  f'    have ht : {cases_t} := by omega',
                  f'    rcases hr with {split_r} <;> rcases ht with {split_t} <;> decide'])
    return proof

def point_proof(tag,G,p,b,holes):
    target=f'Universal (PendantPivot.Growth (edge {G}) {p} {b} r t)'
    lines=[f'theorem {tag}proved (r t : ℕ) : {target}',
           f'    (29+2*r+2*t+{tag}cost r t) := by',
           '  intro V _ R ht',
           f'  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →',
           f'    Embeds (PendantPivot.Growth (edge {G}) {p} {b} r t) R',
           '  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :',
           '      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h',
           f'  change Q ({tag}cost r t)',
           f'  unfold {tag}cost']
    for r,t,e,nm in holes:
        lines += [f'  refine pick (r={r} ∧ t={t}) _ _ ?_ (fun _ => ?_)',
                  f'  · rintro ⟨rfl,rfl⟩; exact {nm} R ht']
    lines += [f'  exact {tag}tail r t _ (by omega) (by omega) R ht']
    return lines

def build(batch,items):
    ns=f'SingleFamilies{batch:02d}'
    w=Certificates(); heads=[];points=[]
    # Reflection at the final label map avoids distinct proofs for isomorphic targets.
    for i,row,p,b in items:
        base=tree(row);G=w.declare(base)
        labels,F,roots,leaves=template(row,p,b)
        f=len(labels);a=len(leaves);B=bound(F)
        assert (f,a,len(roots))==(12,3,1)
        gap=B-15
        H=w.declare(F);fb=w.prove(F)
        mark='{'+str(roots[0])+'}'
        roles={z:f'.inl (some {k})' for k,z in enumerate(labels)}
        roles[p]='.inl none';roles.update({v:f'.inr {j}' for j,v in enumerate(leaves)})
        tag='s'+str(i);lab=tag+'labels';cost=tag+'cost';ex=tag+'coreCost'
        w.put(f'def {lab} : Fin 16 → Option (Fin 12) ⊕ Fin 3 := '+vector(roles[j] for j in range(16)))
        cores=[]
        for t in range(B-f):
            T=pruned(F,roots,t);M=2*(f+t)
            for e in range(2*B-M+1):
                result=w.witness(T,M+e)
                if result:break
            assert result
            K,J,h,ix,reverse=w.mapping(T,result)
            inp='(Sum.elim (Option.elim · '+str(ix[0])+' '+vector(ix[j+1] for j in range(f))+') '+vector(ix[f+1+j] for j in range(t))+')'
            cores.append((e,inp,flag(reverse),J,h))
        if any(c[0] for c in cores):
            w.put(f'def {ex} : ℕ → ℕ',*(f'  | {j} => {c[0]}' for j,c in enumerate(cores) if c[0]),'  | _ => 0')
        else:w.put(f'def {ex} (_ : ℕ) : ℕ := 0')
        short=[f'theorem {tag}pruned (j e : ℕ) (small : 12+j<{B}) (enough : {ex} j≤e) :',
               f'    Universal (PendantPivot.Forward (edge {H}) {mark} j) (2*(12+j)+e) := by',
               '  have choices : '+' ∨ '.join(f'j={j}' for j in range(len(cores)))+' := by omega',
               '  rcases choices with '+'|'.join('rfl' for j in cores)]
        for j,(e,inp,flip,J,h) in enumerate(cores):
            short.extend([f'  · change {e}≤_ at enough',f'    exact @SingleCatalog.placed _ _ _ _ _ {J} {inp} {flip} (by decide) (by decide) (by exact @{h}) (by omega)'])
        w.put(*short)
        old=f'(edge {G})' if b else f'(rev (edge {G}))'
        lines=[f'theorem {tag}tail (r t e : ℕ) (degree : {gap}≤r+2*t+e) (core : {ex} t≤e) :',
               f'    Universal (PendantPivot.Growth (edge {G}) {p} {flag(b)} r t) (29+2*r+2*t+e) := by']
        if not b:lines.append('  apply PendantPivot.reversed')
        lines += [f'  apply PendantPivot.labelled (D:={old}) (p:={p}) (edge {H}) {mark} 3 ⟨{lab},by decide⟩ rfl (by decide)',
                  '  intro V _ R ht size',
                  f'  apply PendantPivot.at_counts (B:={B}) (a:=3+r) (extra:=e) (edge {H}) {mark} (by exact @{fb})',
                  f'    (by omega) (by decide) (fun h => by exact @{tag}pruned t e h core)',
                  f'    (fun _ => by rw [Fintype.card_fin, show ({mark} : Finset (Fin 12)).card=1 by decide]; omega) R ht',
                  '  rw [Fintype.card_fin]; omega']
        w.put(*lines)
        holes=[]
        for t in range((gap+1)//2):
            for r in range(gap-2*t):
                e0=max(cores[t][0],gap-r-2*t)
                T=add(add(base,p,b,t),p,not b,r)
                result=None
                for e in range(min(e0,2)):
                    result=w.witness(T,29+2*r+2*t+e)
                    if result:break
                if result:
                    K,J,h,ix,rev=w.mapping(T,result)
                    inp='(Sum.elim (Sum.elim '+vector(ix[j] for j in range(16))+' '+vector(ix[16+j] for j in range(t))+') '+vector(ix[16+t+j] for j in range(r))+')'
                    nm=f'{tag}r{r}t{t}'
                    w.put(f'theorem {nm} : Universal (PendantPivot.Growth (edge {G}) {p} {flag(b)} {r} {t}) {29+2*r+2*t+e} :=',
                          f'  SingleCatalog.placed _ {J} {inp} {flag(rev)} (by decide) (by decide) (by exact @{h}) (by decide)')
                    holes.append((r,t,e,nm))
                else:e=e0
                points.append((row['id'],p,b,r,t,e))
        capped=max([0]+[q[0] for q in cores]+[q[-1] for q in points if q[:3]==(row['id'],p,b)])
        # A row of r-values in a fixed t is finite. By construction every
        # exceptional pair has its own proof or is covered by the degree bound.
        w.put(f'def {cost} (r t : ℕ) : ℕ :=',
              *(f'  if r={r} ∧ t={t} then {e} else' for r,t,e,_ in holes),
              f'  max ({ex} t) ({gap}-(r+2*t))')
        general=point_proof(tag,G,p,flag(b),holes)
        w.put(*general)
        mx=max(c[0] for c in cores)
        cap=cap_proof(tag,capped,mx,gap,len(holes))
        w.put(*cap)
        w.put(f'noncomputable def {tag} : SingleCatalog.Site :=',
              f'  ⟨"{row["id"]}",{G},{p},{flag(b)},{cost},{capped},{tag}cap,fun r t => by exact @{tag}proved r t⟩')
        heads.append((i,row['id'],p,b,B,gap,' '.join(str(c[0]) for c in cores),capped,ns+'.'+tag))
        print(i,row['id'],B,capped,flush=True)
    return {f'Sumner_{ns}.lean':file_text(['Sumner_EqualScore'],ns,w.blocks),
            f'sites{batch:02d}.csv':table(('index','mat_id','pivot','outgoing','B','gap','pruned_extras','uniform_extra','declaration'),heads),
            f'points{batch:02d}.csv':table(('mat_id','pivot','outgoing','r','t','extra'),points)}

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('batch',type=int);ap.add_argument('--write',action='store_true');args=ap.parse_args()
    chosen=[(i,row,p,b) for i,(_,row,p,b) in enumerate(s for s in sites() if s[0]==3)]
    assert len(chosen)==121
    # Independent groups, each using the complete earlier proof bank.
    part=chosen[args.batch*4:(args.batch+1)*4]
    assert part
    for name,data in build(args.batch,part).items():
        path=Path(os.environ.get("SUMNER_CERT_DIR",str(HERE)))/name
        if args.write:path.write_text(data)
        else:assert path.read_text()==data,name
if __name__=='__main__':main()
