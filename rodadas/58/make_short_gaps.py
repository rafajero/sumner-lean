"""Certify the positive counts below thresholds two and three in round 57."""
import argparse
import csv
from io import StringIO
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'57'))
from leaf_catalog import Reuse, add, canonical, graph, records
from port_emit import commit_outputs, file_text, rule_list, vector
from port_search import req, residual_scores, single_schedule, strategy, window

def certify(w,c,M,tag):
    g=w.declare(c); qs=[req(c,v) for v in c[0]]; h='fixed'+tag
    win=window(M,qs)
    if win:
        _,a,b,roots=win
        rs=rule_list([w.pivot(c,i) for i in roots],'Rule',g)
        body=[f'by_window {rs} {M} {a} {b} (by decide) (by decide)']
    else:
        plan=strategy(c,M,qs)
        if plan is not None:body=w.cross(c,M,plan)
        else:
            ds=residual_scores(M,qs)
            for rev in (False,True):
                t=graph(c[0],[(v,u) for u,v in c[1]]) if rev else c
                l,hg=(M-1-ds[-1],M-1-ds[0]) if rev else (ds[0],ds[-1])
                schedule=single_schedule(t,M,l,hg)
                if schedule is not None:break
            if schedule is None:return None
            body=w.growth(c,M,(rev,l,hg,schedule))
    w.put(f'theorem {h} : Universal (edge {g}) {M} :=',*['  '+z for z in body])
    return g,h

def generate():
    rr=list(csv.DictReader((HERE.parent/'57'/'thresholds.csv').open()))
    rows={i:t for i,r,t in records()}; good={}; misses=set(); report=StringIO()
    cw=csv.writer(report,lineterminator='\n');cw.writerow(('mat_id','pivot','outgoing','initial_threshold','leaf_count','representative','status'))
    w=Reuse(); chunks={};previous=['Sumner_LeafGap'];names=[]; close=[]
    def flush():
        if not w.blocks:return
        name=f'Sumner_ShortGaps{len(chunks)+1:02d}'
        chunks[name+'.lean']=file_text(previous,'ShortGaps',w.blocks)
        previous[:]=[name];w.blocks.clear()
    for row in rr:
        i,p,a,b=map(int,(row['catalog_index'],row['pivot'],row['threshold'],row['outgoing_new_leaves']))
        if a not in (2,3):continue
        t=rows[i]; tag=row['mat_id'][4:];G='PortBatch.entry'+tag+'.tree';flag=str(bool(b)).lower()
        fixed=[]
        for j in range(1,a):
            c=add(t,p,b,j); key,order,rev=canonical(c); M=30+2*j; label=f'{tag}v{p}n{j}'
            if key not in good and key not in misses:
                answer=certify(w,c,M,label)
                if answer is None:misses.add(key)
                else:good[key]=(*answer,order,rev)
            if key in misses:
                cw.writerow((row['mat_id'],p,b,a,j,'','open'));continue
            g,h,order0,rev0=good[key];m=dict(zip(order,order0))
            code='(Sum.elim '+vector(m[v] for v in range(16))+' '+vector(m[v] for v in range(16,16+j))+')'
            name='gap'+label
            w.put(f'theorem {name} : Universal (LeafTransfer.Add (edge {G}) {p} {flag} {j}) {M} :=',
                  f'  LeafCertificates.expanded {G} {p} {flag} {g} {code} {str(rev!=rev0).lower()}',
                  f'    (by decide) (by decide) (by decide) (by exact @{h}) (by decide)')
            fixed.append(name);cw.writerow((row['mat_id'],p,b,a,j,h,'proved'))
        if len(fixed)==a-1:
            en=row['lean_entry']; local=f'full{tag}v{p}'
            close.append(f'noncomputable def {local} : LeafCertificates.CompleteSite :=\n'
                f'  ⟨"{row["mat_id"]}",{G},{p},{flag},by\n'
                f'    apply LeafCertificates.complete (a:={a}) (by exact PureSites.{en}.certified) (by exact @PortBatch.case{tag})\n'
                '    intro t pos lt V _ R law room\n'
                '    have cases : '+' ∨ '.join(f't={j}' for j in range(1,a))+' := by omega\n'
                +'    rcases cases with '+'|'.join('rfl' for _ in fixed)+'\n'
                +'\n'.join(f'    · exact {name} R law room' for name in fixed)+'⟩')
            names.append(local)
        if len(w.blocks)>=130:flush()
    flush()
    from port_emit import lean_list
    close+=['noncomputable def closed : List LeafCertificates.CompleteSite :=\n  '+lean_list(names),
            f'theorem all_counts (i : Fin {len(names)}) (t : ℕ) : Universal (LeafTransfer.Add (edge (closed.get i).G) (closed.get i).pivot (closed.get i).outgoing t) (30+2*t) := by intro V _ R ht room; exact (closed.get i).certified t (Nat.zero_le t) R ht room']
    chunks['Sumner_ShortGapsAll.lean']=file_text(previous+['Sumner_PureSitesAll'],'ShortGaps',close)
    chunks['small_counts.csv']=report.getvalue()
    print('Closed sites:',len(names),'distinct certificates:',len(good),'unresolved shapes:',len(misses),flush=True)
    from pack_gaps import pack
    return pack(chunks)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);m=p.add_mutually_exclusive_group(required=True)
    m.add_argument('--write',action='store_true');m.add_argument('--check',action='store_true')
    args=p.parse_args();commit_outputs(HERE,generate(),args.write)
