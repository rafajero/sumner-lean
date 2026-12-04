"""Join pure and mixed certificates and close the last two labelled seeds."""
import argparse,csv,sys
from io import StringIO
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'57'),str(HERE.parent/'58')]
from leaf_catalog import Reuse,add,records
from port_emit import commit_outputs,file_text,lean_list,vector
from make_short_gaps import certify

def generate():
    w=Reuse(); pure=list(csv.DictReader((HERE.parent/'57'/'thresholds.csv').open()))
    mixed=list(csv.DictReader((HERE/'mixed_sites.csv').open()))
    names=[];out=StringIO();cw=csv.writer(out,lineterminator='\n')
    cw.writerow(('catalog_index','mat_id','pivot','outgoing','certificate','small_counts'))
    heads=['Sumner_LeafGap','Sumner_CatalogMixed']
    dispatch=[]
    for i,row,t in records():
        id=row['id'];tag=id[4:];G='PortBatch.entry'+tag+'.tree';en='s'+tag
        a=sorted((int(z['threshold']),int(z['pivot']),int(z['outgoing_new_leaves']),z['lean_entry']) for z in pure if z['mat_id']==id)
        h=sorted((int(z['threshold']),int(z['pivot']),int(z['outgoing_leaves']),z['lean_entry']) for z in mixed if z['mat_id']==id)
        if a[0][0]<=1:
            lim,p,b,proof=a[0];flag=str(bool(b)).lower()
            # The already certified pure tail supplies all positive counts.
            body=['    intro t _ V _ R law room; cases t with',
                  f'    | zero => exact LeafCertificates.add_zero {p} {flag} (by exact @PortBatch.case{tag}) R law room',
                  f'    | succ t => exact PureSites.{proof}.certified (t+1) (by change {lim}≤t+1; omega) R law room']
            who='pure';short=[]
        else:
            lim,p,b,proof=h[0];flag=str(bool(b)).lower();who='mixed';short=list(range(1,lim))
            checks=[]
            for j in short:
                c=add(t,p,b,j);M=30+2*j
                target=certify(w,c,M,f'{tag}n{j}');assert target is not None,(id,p,j)
                g,pr=target;code='(Sum.elim '+vector(range(16))+' '+vector(range(16,16+j))+')'
                gname=f'short{tag}n{j}'
                w.put(f'theorem {gname} : Universal (LeafTransfer.Add (edge {G}) {p} {flag} {j}) {M} :=',
                      f'  LeafCertificates.expanded {G} {p} {flag} {g} {code} false (by decide) (by decide) (by decide) (by exact @{pr}) (by decide)')
                checks.append(gname);print(id,p,j,M,'finite certificate',flush=True)
            body=['    intro t _ V _ R law room']
            if short:
                body+=['    by_cases large : t=0 ∨ '+str(lim)+'≤t',
                       f'    · exact CatalogMixed.{proof}.sumner t (by exact large) R law room',
                       '    · have cases : '+' ∨ '.join(f't={j}' for j in short)+' := by omega',
                       '      rcases cases with '+'|'.join('rfl' for j in short)]
                body+=['      · exact '+pr+' R law room' for pr in checks]
            else:
                body+=[f'    exact CatalogMixed.{proof}.sumner t (by change t=0 ∨ {lim}≤t; omega) R law room']
        dispatch.append(f'noncomputable def {en} : LeafCertificates.CompleteSite :=\n  ⟨"{id}",{G},{p},{flag},by\n'+'\n'.join(body)+'⟩')
        names.append(en);cw.writerow((i,id,p,b,who,' '.join(map(str,short))))
    dispatch+=['noncomputable def covered : List LeafCertificates.CompleteSite := '+lean_list(names),
        """def sourceIndex (i : Fin 70) : Fin 72 :=
  ⟨if i.val<8 then i.val else if i.val<41 then i.val+1 else i.val+2,by split_ifs <;> omega⟩

theorem source_index_surj (j : Fin 72) (h8 : j.val≠8) (h42 : j.val≠42) :
    ∃ i : Fin 70, sourceIndex i=j := by
  by_cases low : j.val<8
  · refine ⟨⟨j.val,by omega⟩,Fin.ext ?_⟩
    simp [sourceIndex,low]
  by_cases mid : j.val<42
  · refine ⟨⟨j.val-1,by omega⟩,Fin.ext ?_⟩
    have h1 : ¬ j.val-1<8 := by omega
    have h2 : j.val-1<41 := by omega
    simp only [sourceIndex,if_neg h1,if_pos h2]
    omega
  · refine ⟨⟨j.val-2,by omega⟩,Fin.ext ?_⟩
    have h1 : ¬ j.val-2<8 := by omega
    have h2 : ¬ j.val-2<41 := by omega
    simp only [sourceIndex,if_neg h1,if_neg h2]
    omega

theorem source_agrees : ∀ i : Fin 70,(covered.get i).G=(PortBatch.catalog.get (sourceIndex i)).tree := by decide

/-- Every one of the seventy original labelled seeds has a fixed parent and
direction which work for every leaf count, including the original order. -/
theorem one_site_per_seed (j : Fin 72) (h8 : j.val≠8) (h42 : j.val≠42) :
    ∃ (p : Fin 16) (b : Bool),∀ t,Universal (LeafTransfer.Add (edge (PortBatch.catalog.get j).tree) p b t) (30+2*t) := by
  obtain ⟨i,rfl⟩ := source_index_surj j h8 h42
  refine ⟨(covered.get i).pivot,(covered.get i).outgoing,?_⟩
  intro t V _ R law room
  rw [← source_agrees i]
  exact (covered.get i).certified t (Nat.zero_le t) R law room"""]
    return {'Sumner_LastMixedCounts.lean':file_text(heads,'AllSeventy',w.blocks),
            'Sumner_AllSeventy.lean':file_text(['Sumner_LastMixedCounts','Sumner_PureSitesAll'],'AllSeventy',dispatch),
            'one_site_per_seed.csv':out.getvalue()}
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);m=p.add_mutually_exclusive_group(required=True)
    m.add_argument('--write',action='store_true');m.add_argument('--check',action='store_true')
    args=p.parse_args();commit_outputs(HERE,generate(),args.write)
