"""Compute a certified threshold at every pure pivot of the 70 remaining seeds."""
import argparse
import csv
from io import StringIO
from leaf_catalog import HERE, Reuse, bound, delete, normalized, pure, records
from port_emit import commit_outputs, file_text, lean_list

def generate():
    w=Reuse(); chunks={}; entries=[]; output=StringIO(); cw=csv.writer(output,lineterminator='\n')
    cw.writerow(('catalog_index','mat_id','pivot','outgoing_new_leaves','degree','forest_bound','threshold','lean_entry'))
    old=['Sumner_LeafCertificates']
    def flush():
        if not w.blocks:return
        module=f'Sumner_PureSites{len(chunks)+1:02d}'
        chunks[module+'.lean']=file_text(old,'PureSites',w.blocks)
        old[:]=[module]; w.blocks.clear()
    for i,row,t in records():
        tag=row['id'].split('-')[1]
        G='PortBatch.entry'+tag+'.tree'
        for p,b,neigh in pure(t):
            forest=normalized(delete(t,p));F=w.declare(forest);h=w.prove(forest); B=bound(forest)
            a=max(0,B-15-len(neigh)); flag=str(b).lower(); name=f'site{tag}v{p}'
            keep='{'+','.join(map(str,[p,*neigh]))+'}'
            w.put(f'noncomputable def {name} : LeafCertificates.Entry :=',
                  f'  ⟨"{row["id"]}",{G},{p},{flag},{a},LeafCertificates.tail {G} {p} {flag} {F} {B} {a}',
                  f'    (by exact @PortBatch.case{tag}) (by exact @{h}) (by decide) {keep}',
                  '    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩')
            entries.append(name);cw.writerow((i,row['id'],p,int(b),len(neigh),B,a,name))
        if len(w.blocks)>=160:flush()
    flush()
    chunks['Sumner_PureSitesAll.lean']=file_text(old+['Sumner_UniformPure'],'PureSites',[
        'noncomputable def catalog : List LeafCertificates.Entry :=\n  '+lean_list(entries),
        f'theorem site_count : catalog.length={len(entries)} := rfl',
        f'theorem all_tails (i : Fin {len(entries)}) : LeafCertificates.PureTail (catalog.get i).G (catalog.get i).pivot (catalog.get i).outgoing (catalog.get i).threshold := (catalog.get i).certified'])
    chunks['thresholds.csv']=output.getvalue()
    from batches import regroup
    result=regroup(chunks,'Sumner_PureSites','Sumner_PureSitesAll.lean','PureSites',['Sumner_LeafCertificates'],4,160)
    count=sum(k.endswith('.lean') and k!='Sumner_PureSitesAll.lean' for k in result)
    print(len(entries),'labelled pure pivots;',count,'Lean certificate modules',flush=True)
    return result

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    m=parser.add_mutually_exclusive_group(required=True)
    m.add_argument('--write',action='store_true');m.add_argument('--check',action='store_true')
    args=parser.parse_args();commit_outputs(HERE,generate(),args.write)
