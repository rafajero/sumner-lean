import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'97'))
from after97 import R,q,BASE,changed,edges
from collections import Counter
def main(folder):
    d=Path(folder);h=q.H;Q=q.mask([2,5,9,20])
    rot=lambda x:x if x<21 else 21+(x-20)%21
    assert all(R[x]>>y&1==R[rot(x)]>>rot(y)&1 for x in range(42) for y in range(42))
    counts=Counter(); out=open(d/'jobs','w')
    with open(d/'cases','w') as records:
        for phase in ['keep','invert']:
            for line in (d/phase).read_text().splitlines():
                a,b,c,n,quartet=map(int,line.split());es=[edges[i] for i in [a,b,c]]
                r=changed(BASE+es)
                assert bool(quartet)==all((~r[x]&Q).bit_count()>=2 for x in q.bits(q.V^Q))
                state=q.classify(r)
                simple=[]
                if state not in ['core lost','profile changed']:
                    for w in range(21,42):
                        g=(w,)+h[1:]
                        if (q.destinations(r,h,0)>>w&1) and min(q.sig(r,g)[:2])>=5 and q.sig(r,g)[2]>=10:simple.append(w)
                counts[phase,quartet,state,bool(simple)]+=n
                print(a,b,c,n,quartet,state.replace(' ','_'),simple[:1],file=records)
                if not quartet:print(a,b,c,n,*r,file=out)
    out.close();print(counts)
if __name__=='__main__':main(sys.argv[1])
