"""Fourth reversals of the reserve-free, valid triple representatives of R98."""
from pathlib import Path
import csv,sys
from collections import Counter,defaultdict
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'99'))
from verify99 import q,H,changed,BASE,edges,full

def spine(r,h):
    return all(bool(r[y] >> x & 1)==(i%2==0) for i,(x,y) in enumerate(zip(h,h[1:])))
def valid(r):
    return spine(r,H) and q.sig(r,H)==(5,5,9)
def pools(r,h):
    free=q.V^q.mask(h)
    return r[h[0]]&free, ~r[h[-1]]&free
def seeds():
    path=Path(__file__).resolve().parents[1]/'98'/'candidates.tsv'
    for row in csv.DictReader(path.open(),delimiter='\t'):
        if row['spine']!='repair_1' or row['Q']!='0' or any(int(row[k]) for k in row if k.startswith(('out','in'))):continue
        es=[edges[int(row['arc'+str(k)])] for k in (1,2,3)]
        r=changed(BASE+es)
        yield es,r,[h for h in q.children(r,H) if full(r,h)]
def run():
    groups=defaultdict(list)
    for es,r,g in seeds():groups[len(g)].append((es,r,g))
    assert {k:len(v) for k,v in groups.items()}=={1:3,3:40,22:1}
    residual=[]
    for n in (3,22):
        counts=Counter()
        for es,r,good in groups[n]:
            always=set(good); points=Counter(); validcount=0
            for e in edges:
                if e in es:continue
                rr=changed(BASE+es+[e])
                if not valid(rr):continue
                validcount+=1
                ok={h for h in good if spine(rr,h) and full(rr,h)}
                always &= ok
                points[len(ok)]+=1
                if not ok:residual.append((es,e,rr))
            counts.update(points)
            right=pools(r,H)[1]
            info=[(next(i for i in range(12) if h[i]!=H[i]),h[0],h[-1],q.sig(r,h),right==pools(r,h)[1]) for h in sorted(always)]
            print('seed',es,'valid',validcount,'robust',info,'survivors',sorted(points.items()))
        print('group',n,counts,flush=True)
    for es,e,rr in residual:print('candidate',es,e,q.classify(rr))
    print('candidates',len(residual))
if __name__=='__main__':run()
