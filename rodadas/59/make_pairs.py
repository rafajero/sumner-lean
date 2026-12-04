"""Select and certify pairs whose two one-sided forest estimates cover the quadrant."""
import argparse,csv,sys
from io import StringIO
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'57'))
from leaf_catalog import Reuse,bound,components,delete,merged,nbr,normalized,pure,records
from port_emit import commit_outputs,file_text,lean_list,vector

def half(t,p,q):
    ps=components(delete(t,p));c=next(c for c in ps if q in c[0]);h=merged(tuple(z for z in ps if z!=c))
    n=len(c[0]);u=c[0].index(q);f=normalized(delete(c,q))
    C,H=normalized(c),normalized(h);a=bound(C);b=bound(f);z=bound(H)
    deg=sum(q in e for e in c[1]);const=max(b+n-1-deg,n+z)
    return a,const,(c,h,C,H,f,u,n,a,b,z)

def generate():
    w=Reuse();pack=[]; report=StringIO();cw=csv.writer(report,lineterminator='\n')
    cw.writerow(('mat_id','incoming_leaves_at','outgoing_leaves_at','A_after_p','C_after_p','A_after_q','C_after_q','theorem'))
    extras="""open Finset LeafTransfer MixedBrooms.Attachment.Graft
private instance {U W : Type} {D : U → U → Prop} {E : W → W → Prop}
    [DecidableRel D] [DecidableRel E] : DecidableRel (ForestBudget.Split D E) := by
  rintro (i|i) (j|j) <;> unfold ForestBudget.Split <;> infer_instance
structure Entry where
  id : String
  G : Edges 16
  p : Fin 16
  q : Fin 16
  certified : ∀ r s,Universal (Add (Add (edge G) p false r) (.inl q) true s) (30+2*r+2*s)"""
    w.put(extras); names=[]
    thresholds={(r['mat_id'],int(r['pivot'])):int(r['threshold']) for r in csv.DictReader((HERE.parent/'57'/'thresholds.csv').open())}
    for i,row,t in records():
        tag=row['id'][4:];G='PortBatch.entry'+tag+'.tree'
        pivots=[x for x in pure(t) if thresholds[row['id'],x[0]]<=1]
        for p,b,pn in pivots:
          for q,d,qn in pivots:
            if b or not d:continue
            params=[half(t,p,q),half(t,q,p)]
            if any(max(a,c)>15+len(adj) for (a,c,_),adj in zip(params,(pn,qn))):continue
            pre=f'k{tag}v{p}x{q}';ss=[]
            for j,(x,other,flag,ns) in enumerate(((p,q,False,pn),(q,p,True,qn))):
                cost,const,(c,h,C,H,f,u,n,a,bb,z)=params[j]
                pref=pre+('P' if j==0 else 'Q');fl=str(flag).lower();of=str(not flag).lower()
                gs=[w.declare(v) for v in (C,H,f)];hs=[w.prove(v) for v in (C,H,f)]
                L,T,F=gs;c0,h0,f0=hs
                ty=f'(ForestBudget.Split (edge {L}) (edge {T}))'
                code=vector('none' if v==x else f'some (.inl {c[0].index(v)})' if v in c[0] else f'some (.inr {h[0].index(v)})' for v in t[0])
                w.put(f'private def {pref}map : Fin 16 → Option (Fin {n} ⊕ Fin {15-n}) := {code}',
                      f'private def {pref}cut : Cut (edge {G}) {x} {fl} {ty} :=',
                      f'  ⟨⟨{pref}map,by decide⟩,rfl,by decide⟩')
                keep='{'+','.join(map(str,[x,*ns]))+'}'
                w.put(f'private noncomputable def {pref}keep : Finset (Fin 16) := {keep}',
                      f'private theorem {pref}safe : ∀ i∈{pref}keep,i={x} ∨ orient (edge {G}) (!{fl}) {x} i := by unfold orient; decide')
                cap=max(a,n+z)
                w.put(f'private theorem {pref}axis (t : ℕ) : Universal (Add (edge {G}) {x} {fl} t) (30+2*t) := by',
                      f'  have forest : Universal {ty} {cap} := by',
                      f'    intro V _ R ht room; apply ForestBudget.pack (by exact @{c0}) (by exact @{h0}) R ht',
                      '    simpa only [Fintype.card_fin] using room',
                      '  intro V _ R ht room',
                      f'  apply transfer {pref}cut (by exact @PortBatch.case{tag}) (by exact @forest) {pref}keep {pref}safe t (30+2*t) (by omega) _ R ht room',
                      f'  rw [Fintype.card_fin,show {pref}keep.card={len(ns)+1} by decide]; omega')
                local=[u,*nbr(C,u,not flag)]; blocked='{'+','.join(map(str,local))+'}'
                w.put(f'private theorem {pref}forest (s : ℕ) : Universal (Add {ty} (.inl {u}) {of} s) (max ({cost}+2*s) ({const}+s)) := by',
                      f'  let cut := LeafCertificates.cut {L} {u} {of} {F} (by decide)',
                      f'  let keep : Finset (Fin {n}) := {blocked}',
                      f'  have safe : ∀ i∈keep,i={u} ∨ orient (edge {L}) (!{of}) {u} i := by unfold orient; decide',
                      '  intro V _ R ht room',
                      f'  apply surviving_component (H:=edge {T}) cut keep safe (by exact @{c0}) (by exact @{f0}) (by exact @{h0}) s R ht',
                      f'  rw [Fintype.card_fin,show keep.card={len(local)} by decide]; exact room')
                ss.append((pref,u,len(ns)+1))
            (P,uq,kp),(Q,up,kq)=ss;A,C=params[0][:2];U,V=params[1][:2];name='pair'+pre[1:]
            w.put(f'theorem {name} (r s : ℕ) : Universal (Add (Add (edge {G}) {p} false r) (.inl {q}) true s) (30+2*r+2*s) := by',
                  '  intro V _ R ht room',
                  f'  apply two_pivots {P}cut {Q}cut (.inl {uq}) (.inl {up}) rfl rfl {P}keep {Q}keep {P}safe {Q}safe',
                  f'    r s (30+2*r+2*s) (30+2*r) (30+2*s) (max ({A}+2*s) ({C}+s)) (max ({U}+2*r) ({V}+r))',
                  f'    (by exact @{P}axis r) (by exact @{Q}axis s) (by exact @{P}forest s) (by exact @{Q}forest r) _ R ht room',
                  f'  rw [Fintype.card_fin,show {P}keep.card={kp} by decide,show {Q}keep.card={kq} by decide]; omega')
            en='item'+pre[1:]; w.put(f'noncomputable def {en} : Entry := ⟨"{row["id"]}",{G},{p},{q},fun r s => by exact @{name} r s⟩')
            names.append(en);cw.writerow((row['id'],p,q,A,C,U,V,name))
    w.put('noncomputable def pairs : List Entry := '+lean_list(names),
          f'theorem all_pairs (i : Fin {len(names)}) (r s : ℕ) : Universal (Add (Add (edge (pairs.get i).G) (pairs.get i).p false r) (.inl (pairs.get i).q) true s) (30+2*r+2*s) := by intro V _ R ht room; exact (pairs.get i).certified r s R ht room')
    print(len(names),'two-pivot certificates',flush=True)
    # Parent cuts and local auxiliary declarations stay in one module.
    return {'Sumner_CatalogPairs.lean':file_text(['Sumner_LeafCertificates','Sumner_TwoPivotCriterion'],'CatalogPairs',w.blocks),'pairs.csv':report.getvalue()}
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);m=p.add_mutually_exclusive_group(required=True)
    m.add_argument('--write',action='store_true');m.add_argument('--check',action='store_true')
    args=p.parse_args();commit_outputs(HERE,generate(),args.write)
