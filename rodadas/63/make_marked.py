"""Produce labelled Lean instances of every successful common-root test."""
from marked_screen import *
from certificates import Certificates,vector,file_text
from io import StringIO

def generate():
    w=Certificates();report=StringIO();cw=csv.writer(report,lineterminator='\n')
    cw.writerow(('mat_id','pivot','outgoing','old_leaves','r','t','witness_order','witness_bound','host','declaration'))
    w.put('private instance emptyDec (X : Type) : DecidableRel (LeafTransfer.Empty X) := fun _ _ => isFalse id')
    for i,(row,p,b,a,F,x,K,inc,out,r,t,B,kind) in enumerate(positive()):
        T=__import__('screen').tree(row);G=w.declare(T);H=w.declare(F);J=w.declare(K);f=len(F[0]);k=len(K[0])
        if kind=='recursive':proof=w.prove(K)
        else:
            ans=w.witness(K,B);assert ans
            _,J0,h,ix,flip=w.mapping(K,ans)
            proof='witness'+str(i)
            w.put(f'theorem {proof} : Universal (edge {J}) {B} :=',
                  f'  LeafCertificates.relabel {J} {J0} {vector(ix[z] for z in K[0])} {str(flip).lower()} (by decide) (by decide) (by exact @{h}) (by decide)')
        labels,_,root,leaves=template(row,p,b)
        roles={v:f'.inl (some {j})' for j,v in enumerate(labels)};roles[p]='.inl none';roles.update({v:f'.inr {j}' for j,v in enumerate(leaves)})
        flag=str(bool(b)).lower();name='case'+str(i);rev='(edge '+G+')' if b else '(rev (edge '+G+'))'
        sr='(Sum.elim (Sum.elim (fun _ => '+str(x)+') '+vector(out[:t])+') '+vector(inc[:a+r])+')'
        code=vector(roles[v] for v in T[0])
        w.put(f'def labels{i} : Fin 16 → Option (Fin {f}) ⊕ Fin {a} := '+code)
        lines=[f'theorem {name} : Universal (PendantPivot.Growth (edge {G}) {p} {flag} {r} {t}) {k+B} := by']
        if not b:lines.append('  apply PendantPivot.reversed')
        lines.extend([f'  apply PendantPivot.labelled (D:={rev}) (p:={p}) (edge {H}) '+'{'+str(x)+'} '+str(a)+f' ⟨labels{i},by decide⟩ rfl (by decide)',
                      '  intro V _ R law room',
                      f'  exact RootBridge.one_branch (edge {H}) {x} {a+r} {t} (edge {J})',
                      f'    ⟨{sr},by decide⟩ ⟨{vector(range(f))},by decide⟩ rfl (by decide) (by decide)',
                      f'    (by exact @{proof}) R law (by rw [Fintype.card_fin]; exact room)'])
        w.put(*lines);cw.writerow((row['id'],p,b,a,r,t,k,B,k+B,name))
    return {'Sumner_MarkedCases.lean':file_text(['Sumner_MarkedRootLink','Sumner_SingleCatalog'],'MarkedBranches',w.blocks),'marked_cases.csv':report.getvalue()}

if __name__=='__main__':
    write='--write' in sys.argv
    for fn,s in generate().items():
        p=HERE/fn
        if write:p.write_text(s)
        else:assert p.read_text()==s
