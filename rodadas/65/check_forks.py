"""Rebuild the ordered choices and verify the labelled changes and the bounds."""
import csv, itertools, sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'62'))
from screen import sites, template, tree, graph, canonical, split_at
bounds=list(csv.DictReader((HERE.parent/'62'/'sites.csv').open()))
shapes=set(); strong=set(); bases=set(); tests=0
for i,(_,entry,p,b) in enumerate(k for k in sites() if k[0]==3):
    vs,arcs=tree(entry)
    lab,F,root,leaves=template(entry,p,b)
    bases.add(canonical((vs,arcs))[0])
    for a,u,v in itertools.permutations(leaves):
        for outward in (False,True):
            old={(u,p),(v,p)} if b else {(p,u),(p,v)}
            new={(a,u),(a,v)} if outward else {(u,a),(v,a)}
            result=(set(arcs)-old)|new
            assert set(arcs)-result==old and result-set(arcs)==new and len(result)==15
            T=graph(vs,result)
            left,right=split_at(T,p)
            assert sorted(len(k[0]) for side in (left,right) for k in side)==[3,12]
            assert next(k for side in (left,right) for k in side if len(k[0])==3)==graph([a,u,v],new)
            key=canonical(T)[0]
            shapes.add(key)
            if int(bounds[i]['uniform_extra'])==0:strong.add(key)
            tests+=1
assert tests==1452 and len(bases)==95 and len(bounds)==121
print(f'{tests} labelled choices, {len(shapes)} distinct fork shapes, {len(strong)} with a strong extension at r>=1, {len(bases & shapes)} among the original base shapes.')
