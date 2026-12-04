"""Keep nontrivial old branches on the side of the new leaves at a mixed pivot."""
import argparse,csv,sys
from io import StringIO
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'57'))
from leaf_catalog import Reuse,bound,graph,merged,normalized,records,split_at
from port_emit import commit_outputs,file_text,lean_list
from make_certificates import roles

def generate():
    w=Reuse();names=[]; report=StringIO();cw=csv.writer(report,lineterminator='\n')
    cw.writerow(('mat_id','pivot','outgoing_leaves','opposite_order','same_side_order','same_side_bound','threshold','same_side_component_sizes','lean_entry'))
    for i,row,t in records():
      tag=row['id'][4:];G='PortBatch.entry'+tag+'.tree'
      for p in t[0]:
        sides=split_at(t,p)
        if not all(sides):continue
        for outbound in (False,True):
            side=sides[int(outbound)];opp=sides[1-int(outbound)]
            if not any(len(c[0])>=2 for c in side):continue
            def turn(g):return g if outbound else graph(g[0],[(v,u) for u,v in g[1]])
            l=merged(opp);r=merged(side);ll=len(l[0]);rr=len(r[0]);assert ll+rr==15
            lo=normalized(turn(l));ro=normalized(turn(r)); A=bound(lo);B=bound(ro)
            if A!=ll:continue
            threshold=B-rr;assert threshold>=0
            L,F=w.declare(lo),w.declare(ro);lh,rh=w.prove(lo),w.prove(ro)
            H=G if outbound else w.declare(turn(t));flag=str(outbound).lower()
            code=roles(t[0],l[0],r[0],p);name=f'm{tag}v{p}'+('Out' if outbound else 'In')
            w.put(f'private def {name}map : Fin 16 → Fin {ll} ⊕ (Fin {rr} ⊕ Unit) := {code}',
                  f'private theorem {name}forward (t : ℕ) (h : {threshold}≤t) : Universal (LeafTransfer.Add (edge {H}) {p} true t) (29+2*t) := by',
                  f'  intro V _ R law room; apply MixedBranch.grow (p:={p}) (L:=edge {L}) (F:=edge {F}) ⟨{name}map,by decide⟩ rfl',
                  f'    (by decide) (by exact @{lh}) (by exact @{rh}) t R law',
                  '  rw [Fintype.card_fin]; omega')
            strong=(f'by exact @{name}forward t h' if outbound else
                    f'by exact @MixedBranch.reverse_add _ (edge {G}) (edge {H}) {p} t (29+2*t) (by decide) (by exact @{name}forward t h)')
            w.put(f'private theorem {name}strong (t : ℕ) (h : {threshold}≤t) : Universal (LeafTransfer.Add (edge {G}) {p} {flag} t) (29+2*t) := {strong}',
                  f'noncomputable def {name} : MixedBranch.Entry where',
                  f'  id := "{row["id"]}"',f'  G := {G}',f'  pivot := {p}',f'  outgoing := {flag}',f'  threshold := {threshold}',
                  f'  strong := fun t h => by exact @{name}strong t h',
                  '  sumner := by',
                  '    intro t ok V _ R law room; rcases ok with rfl|h',
                  f'    · exact LeafCertificates.add_zero {p} {flag} (by exact @PortBatch.case{tag}) R law room',
                  f'    · exact {name}strong t h R law (by omega)')
            names.append(name); cw.writerow((row['id'],p,int(outbound),ll,rr,B,threshold,' '.join(str(len(c[0])) for c in side),name))
    w.put('noncomputable def mixed : List MixedBranch.Entry := '+lean_list(names),
          f'theorem all_mixed (i : Fin {len(names)}) (t : ℕ) (h : (mixed.get i).threshold≤t) : Universal (LeafTransfer.Add (edge (mixed.get i).G) (mixed.get i).pivot (mixed.get i).outgoing t) (29+2*t) := by intro V _ R ht room; exact (mixed.get i).strong t h R ht room')
    print(len(names),'mixed-pivot rows',flush=True)
    return {'Sumner_CatalogMixed.lean':file_text(['Sumner_MixedBranch'],'CatalogMixed',w.blocks),'mixed_sites.csv':report.getvalue()}
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);m=p.add_mutually_exclusive_group(required=True)
    m.add_argument('--write',action='store_true');m.add_argument('--check',action='store_true')
    args=p.parse_args();commit_outputs(HERE,generate(),args.write)
