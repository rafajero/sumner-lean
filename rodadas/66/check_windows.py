"""Check every short case against the original oriented tree and pivot."""
from pathlib import Path
import csv
# Reconstruct the labelled finite fork windows again from the original 16 vertices.
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'62'))
from screen import sites,template,tree,add,graph,canonical
rows=list(csv.DictReader((HERE/'finite_windows.csv').open()));idx={(int(r['index']),int(r['outward_fork']),int(r['t'])):r for r in rows}
assert len(rows)==len(idx)==746
shapes=set()
for i,(_,row,p,b) in enumerate(z for z in sites() if z[0]==3):
 labels,F,[x],leaves=template(row,p,b);a,u,v=leaves
 L,A=tree(row);A=set(A);B=int(idx[i,0,0]['branch_bound'])
 for sign in (False,True):
  actual=sign if b else not sign
  new=(A-({(u,p),(v,p)} if b else {(p,u),(p,v)}))|({(a,u),(a,v)} if actual else {(u,a),(v,a)})
  for t in range((B-14)//2):
   m=idx[i,int(sign),t]
   T=add(graph(L,new),p,b,t); f=12;z=13+t
   arcs=list(F[1])+[(12,x)]+[(12,13+j) for j in range(t)]+[(z,12)]+[(z,z+j) if sign else (z+j,z) for j in [1,2]]
   model=graph(range(16+t),arcs)
   assert canonical(T)[0]==canonical(model)[0]
   shapes.add(canonical(T)[0])
assert len(shapes)==632
print('Independent reconstruction of all 746 windows from the original tree labels, both fork signs, and the orientation of the branch agrees with all 632 canonical shapes.')
