"""Link the finite windows and tail to the original labelled sites and all permutations."""
import argparse,csv,re,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'62'))
from screen import file_text, vector
from collections import defaultdict

def make(write):
    files={}
    windows=defaultdict(list)
    for row in csv.DictReader((HERE/'finite_windows.csv').open()):windows[int(row['index'])].append(row)
    table=list(csv.DictReader((HERE.parent/'62'/'sites.csv').open()))
    raw='\n'.join(p.read_text() for p in sorted((HERE.parent/'62').glob('Sumner_SingleLayer*.lean')))
    batches=[]
    for start in range(0,len(table),7):
        imports={'Sumner_ForkRange','Sumner_ForkLabels'}
        blocks=['open SingleBranchCases ThreeFork']
        for index in range(start,min(start+7,len(table))):
            row=table[index]; tag=f's{index}'; B=int(row['B'])
            old = re.search(r'^theorem '+tag+r'tail\b.*?(?=\n\n)',raw,re.M|re.S)[0]
            G=re.search(r'Universal \(PendantPivot.Growth \(edge (\w+)\)',old)[1]
            F,x,H=re.search(r'\(a:=3\+r\) \(extra:=e\) \(edge (\w+)\) \{(\d+)\} \(by exact @(\w+)\)',old).groups()
            end=(B-14)//2
            p=int(row['pivot']); b=str(bool(int(row['outgoing']))).lower()
            lines=[f'theorem full{index} (q : Equiv.Perm (Fin 3)) (sign : Bool) (t : ℕ) :',
                   f'    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree {index} q sign)',
                   f'      (ForkSites.site {index}).site.p (ForkSites.site {index}).site.outgoing 0 t) (30+2*t) := by',
                   '  intro V _ R law size',
                   f'  apply ThreeFork.catalogue_map (edge {G}) {p} {b} (edge {F}) {x} ⟨{tag}labels,by decide⟩',
                   f'    ⟨(ForkSites.site {index}).data.leaves,(ForkSites.site {index}).data.inj⟩ rfl (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) q sign t _ _ R law size',
                   '  intro s U _ S hs enough',f'  by_cases room : {B}≤15+2*t',
                   f'  · apply ThreeFork.tail (edge {F}) {x} s {B} t (by exact @{H}) (by decide) room _ S hs enough',
                   '    intro small Z _ ZR hz zz',
                   f'    have cap : {tag}coreCost t≤1 := by unfold {tag}coreCost; '+('split <;> omega' if len(set(row['pruned_extras'].split()))>1 else 'omega'),
                   f'    exact {tag}pruned t 1 small cap ZR hz (by omega)',
                   '  · have choices : '+' ∨ '.join('t='+str(j) for j in range(end))+' := by omega',
                   '    rcases choices with '+'|'.join('rfl' for _ in range(end))+(' <;> cases s' if end>1 else '; cases s')]
            cases=sorted(windows[index],key=lambda r:(int(r['t']),int(r['outward_fork'])))
            assert len(cases)==2*end
            for c in cases:
                ns,g,h=c['module'],c['graph'],c['proof']; imports.add('Sumner_'+ns)
                t=int(c['t']); s=c['outward_fork']=='1';flip=c['reverse']=='1';m=list(map(int,c['coordinate_map'].split()))
                inp='(Sum.elim (Sum.elim (Option.elim · '+str(m[12])+' '+vector(m[:12])+') '+vector(m[13:13+t])+') '+vector(m[13+t:])+')'
                lines += [f'    · exact SingleCatalog.placed (Proto (edge {F}) {x} {t} {str(s).lower()}) {ns}.{g}',
                          f'        {inp} {str(flip).lower()} (by decide) (by decide) (by exact @{ns}.{h}) (by decide) S hs enough']
            blocks.append('\n'.join(lines))
        name=f'Sumner_ForkGroup{start//7:02d}'
        files[name+'.lean']=file_text(sorted(imports),'ForkBoundary',blocks)
        batches.append(name)
    lines=['theorem boundary (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (t : ℕ) :',
           '    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree i q s)',
           '      (ForkSites.site i).site.p (ForkSites.site i).site.outgoing 0 t) (30+2*t) := by',
           '  intro V _ R ht room','  obtain ⟨j,hj⟩ := i']
    lines+=['  match j with']+[f'  | {i} => exact full{i} q s t R ht room' for i in range(len(table))]
    lines+=['  | j+121 => omega']
    quadrant='''theorem all_counts (i : Fin 121) (q : Equiv.Perm (Fin 3)) (s : Bool) (r t : ℕ) :
    SinkExtension.Universal (PendantPivot.Growth (ForkSites.tree i q s)
      (ForkSites.site i).site.p (ForkSites.site i).site.outgoing r t) (30+2*r+2*t) := by
  intro V _ R ht room
  cases r with
  | zero => exact boundary i q s t R ht (by omega)
  | succ r => exact ForkSites.ordinary i q s r t R ht room'''
    files['Sumner_ForkBoundary.lean']=file_text(batches,'ForkBoundary',['\n'.join(lines),quadrant])
    for n,s in files.items():
        p=HERE/n
        if write:p.write_text(s)
        elif p.read_text()!=s:raise ValueError(n)
    print(f'{len(table)} sites linked to the original branch, pivot, and three leaf labels.')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--write',action='store_true');make(ap.parse_args().write)
