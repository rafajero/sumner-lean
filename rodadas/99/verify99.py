from pathlib import Path
import sys,subprocess
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'98'))
from classify98 import R,q,BASE,changed,edges
A=[[(0,18),(17,18),(5,21)],[(3,17),(9,19),(5,21)],[(3,17),(9,20),(5,21)]]
B=[[(p,17),(0,18),(1,21)] for p in (1,16)]
H=q.H; G=(21,)+H[1:]
Z=q.mask([2,4,5,8,13,14,18,19])
def full(r,h):
 a,b,u=q.sig(r,h);return min(a,b)>=5 and u>=10
def run(families,exe,path):
 cases=[];jobs=[];summary=Counter()
 for f,es in enumerate(families):
  rr=changed(BASE+es)
  if families==A:assert q.sig(rr,G)==(16,5,17)
  print('start',f,q.sig(rr,G),'legal replacements and successful targets',
        [(i,list(q.bits(q.destinations(rr,H,i))),[w for w in q.bits(q.destinations(rr,H,i)) if full(rr,H[:i]+(w,)+H[i+1:])]) for i in range(12)])
  for t,e in enumerate(edges):
   if e in es:continue
   r=changed(BASE+es+[e])
   old=(all((r[G[i+1]]>>G[i]&1)==(i%2==0) for i in range(11)) and full(r,G))
   z=all((r[x]&Z).bit_count()>=4 for x in q.bits(q.V^Z))
   state=q.classify(r)
   cases.append((f,t,old,z,state))
   jobs.append(' '.join(map(str,[f,t,0,1,*r])))
 lines=subprocess.check_output([exe],input='\n'.join(jobs)+'\n',text=True).splitlines()
 assert len(lines)==len(cases)
 with open(path,'w') as out:
  print('family\tedge\told_repair\toctet\tstate\tout1..5_in1..5',file=out)
  for (f,t,old,z,state),line in zip(cases,lines):
   ff,tt,_,_,*zs=map(int,line.split());assert (ff,tt)==(f,t)
   summary[f,old,z,state,not any(zs)]+=1
   print(f,t,int(old),int(z),state.replace(' ','_'),*zs,sep='\t',file=out)
 print('counts',summary,flush=True)
 return [(f,t) for (f,t,old,z,state),line in zip(cases,lines) if state=='blocked' and not any(map(int,line.split()[4:]))]
if __name__=='__main__':
 d=Path(sys.argv[2]); hits=run(A,sys.argv[1],d/'routeA.tsv');print('A hits',hits,flush=True)
 if not hits:print('B hits',run(B,sys.argv[1],d/'routeB.tsv'))
