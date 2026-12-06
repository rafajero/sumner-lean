from pathlib import Path
import sys,itertools
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'100'))
from screen100 import q,H,changed,BASE,edges,spine,full

def audit(quads,inp):
    rows,*lines=Path(inp).read_text().splitlines()
    catalog=[tuple(map(int,s.split())) for s in lines]
    host=list(map(int,rows.split()))
    assert host==list(changed(BASE)) and len(set(catalog))==319
    def rotate(x):return x if x<21 else 21+(x-20)%21
    assert all((host[x]>>y&1)==(host[rotate(x)]>>rotate(y)&1) for x in range(42) for y in range(42))
    assert {(i,sum(1<<rotate(x) for x in q.bits(z))) for i,z in catalog}==set(catalog)
    ids={0,3,4,45,54,70,128,139,143,156,161,180,210,215,231,395}
    def canon(t):
        def rot(x,d):return x if x<21 else 21+(x-21+d)%21
        def eid(x,y):return max(x,y)*(max(x,y)-1)//2+min(x,y)
        return min(tuple(sorted(eid(rot(x,d),rot(y,d)) for x,y in (edges[e] for e in t))) for d in range(21))
    def clears(t):
        r=changed(BASE+[edges[e] for e in t])
        return not any(all(((~r[x] if inc else r[x])&z).bit_count()>=5 for x in range(42) if not z>>x&1) for inc,z in catalog)
    live={t for t in itertools.combinations(sorted(ids),3) if not clears(t)}
    hits=total=0
    for t in itertools.combinations(sorted(ids),4):
        ok=all(s in live for s in itertools.combinations(t,3)) and clears(t)
        assert ok==(canon(t) in quads),t
        hits+=ok;total+=1
    print('independent restricted audit',total,hits,flush=True)

def classify(r):
    if not spine(r,H):return 'core lost'
    if q.sig(r,H)!=(5,5,9):return 'profile changed'
    for i in (0,11):
        for g in q.bits(q.destinations(r,H,i)):
            h=H[:i]+(g,)+H[i+1:]
            a,b,u=q.sig(r,h)
            if (a>=10 and b>=5 if i==0 else b>=10 and a>=5):return 'endpoint criterion'
    return q.classify(r)
if __name__=='__main__':
    quads={}
    for line in Path(sys.argv[1]).read_text().splitlines():
        a,b,c,d,n=map(int,line.split());quads[a,b,c,d]=n
    audit(quads,sys.argv[2])
    cnt=Counter();weighted=Counter()
    with open(sys.argv[3],'w') as jobs:
        for i,(t,n) in enumerate(quads.items()):
            r=changed(BASE+[edges[e] for e in t]);s=classify(r);cnt[s]+=1;weighted[s]+=n
            if s=='blocked':print(i,0,0,n,*r,file=jobs)
    print('representatives',cnt,'weighted',weighted,flush=True)
